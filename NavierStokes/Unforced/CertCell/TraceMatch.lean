/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeStatements
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Topology.Limits

/-!
# The trace from above equals the trace from below

For a function of `z` with a weak derivative across `z = 0`, the value at zero can be read from a
strip above or from a strip below, and the two readings agree.
`Breakdown.CertCell.Bridge.traceMatch` proves `TraceMatchHolds`: if `h > 0` and
`HasWeakDerivOn f fz (-(2 * h)) (2 * h)`, then `upperTrace f fz h = lowerTrace f fz h`. The proof
tests the weak derivative with smooth approximations of the hat function on `[-h, h]`.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` use it.

## Motivation

A mode of a perturbation has a weak derivative in `z` across the plane `z = 0`. The cell layer
reads its value on the plane from the cell above and from the cell below. Do the two readings
agree? This module proves that they do. It serves the bridge between the fields of a
perturbation and the cell data in the cell layer (question `unforced`).

## The idea

Let `ψ` be the hat function of height one on `[-h, h]`:
`ψ(z) = (max(z + h, 0) - 2 max(z, 0) + max(z - h, 0))/h`. Its slope is `1/h` on `(-h, 0)` and
`-1/h` on `(0, h)`. The identity of the weak derivative, `∫ f ψ' = -∫ fz ψ`, applied to `ψ`,
reads `lowerTrace f fz h - upperTrace f fz h = 0`. The hat function is not smooth. The module
replaces `max(z, 0)` by the smooth ramp `ε ρ(z/ε)` with `ρ(x) = x · smoothTransition(x)`, which
agrees with `max(z, 0)` outside `(0, ε)`. The resulting test functions are smooth with support
in `(-2h, 2h)`, they and their derivatives are bounded uniformly in `ε`, and they converge to
the hat function and its slope outside three points. Dominated convergence gives the identity
for the hat function.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.traceMatch`: the proposition `TraceMatchHolds`. If
  `h > 0` and `HasWeakDerivOn f fz (-(2h)) (2h)`, then
  `upperTrace f fz h = lowerTrace f fz h`.

The module has 42 private declarations: the ramp, the smooth approximations of the hat
function, their bounds and limits, and the evaluation of the pairing on the four intervals.

## Relations

The proposition, the two trace formulas and `Breakdown.CertCell.Bridge.HasWeakDerivOn` are
defined in `NavierStokes.Unforced.CertCell.BridgeStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`.

## What stays open

Nothing: the lemma is proved for every pair `(f, fz)` with a weak derivative on `(-2h, 2h)`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

private def rampProfile (x : ℝ) : ℝ := x * Real.smoothTransition x

private lemma rampProfile_contDiff : ContDiff ℝ ∞ rampProfile :=
  contDiff_id.mul Real.smoothTransition.contDiff

private lemma rampProfile_of_nonpos {x : ℝ} (hx : x ≤ 0) : rampProfile x = 0 := by
  simp [rampProfile, Real.smoothTransition.zero_of_nonpos hx]

private lemma rampProfile_of_one_le {x : ℝ} (hx : 1 ≤ x) : rampProfile x = x := by
  simp [rampProfile, Real.smoothTransition.one_of_one_le hx]

private lemma deriv_rampProfile_of_neg {x : ℝ} (hx : x < 0) : deriv rampProfile x = 0 := by
  have h : rampProfile =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => rampProfile_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq]
  simp

private lemma deriv_rampProfile_of_one_lt {x : ℝ} (hx : 1 < x) : deriv rampProfile x = 1 := by
  have h : rampProfile =ᶠ[𝓝 x] fun y => y :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => rampProfile_of_one_le (le_of_lt hy)
  rw [h.deriv_eq]
  simp

private lemma deriv_rampProfile_bound : ∃ M : ℝ, ∀ x, |deriv rampProfile x| ≤ M := by
  have hc : Continuous (deriv rampProfile) := rampProfile_contDiff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [deriv_rampProfile_of_neg (by linarith)]
      simp
    · rw [deriv_rampProfile_of_one_lt (by linarith)]
      simp

private def rampAt (ε z : ℝ) : ℝ := ε * rampProfile (z / ε)

private lemma rampAt_contDiff (ε : ℝ) : ContDiff ℝ ∞ (rampAt ε) :=
  contDiff_const.mul (rampProfile_contDiff.comp (contDiff_id.div_const ε))

private lemma rampAt_hasDerivAt {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (rampAt ε) (deriv rampProfile (z / ε)) z := by
  have h1 : HasDerivAt rampProfile (deriv rampProfile (z / ε)) (z / ε) :=
    ((rampProfile_contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) z := (hasDerivAt_id z).div_const ε
  have h3 := (h1.comp z h2).const_mul ε
  have hne : ε ≠ 0 := hε.ne'
  have h4 : ε * (deriv rampProfile (z / ε) * (1 / ε)) = deriv rampProfile (z / ε) := by
    field_simp
  rw [h4] at h3
  exact h3

private lemma rampAt_of_nonpos {ε z : ℝ} (hε : 0 < ε) (hz : z ≤ 0) : rampAt ε z = 0 := by
  rw [rampAt, rampProfile_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hε.le), mul_zero]

private lemma rampAt_of_le {ε z : ℝ} (hε : 0 < ε) (hz : ε ≤ z) : rampAt ε z = z := by
  have hne : ε ≠ 0 := hε.ne'
  have he : ε * (z / ε) = z := by field_simp
  rw [rampAt, rampProfile_of_one_le ((one_le_div hε).2 hz), he]

private lemma abs_rampAt_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) : |rampAt ε z| ≤ |z| := by
  have hne : ε ≠ 0 := hε.ne'
  have he : ε * (z / ε) = z := by field_simp
  have h : rampAt ε z = z * Real.smoothTransition (z / ε) := by
    rw [rampAt, rampProfile, ← mul_assoc, he]
  rw [h, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg (z / ε))]
  exact mul_le_of_le_one_right (abs_nonneg z) (Real.smoothTransition.le_one (z / ε))

private def hatApprox (h ε z : ℝ) : ℝ :=
  (rampAt ε (z + h) - 2 * rampAt ε z + rampAt ε (z - h)) / h

private def hatFn (h z : ℝ) : ℝ := (max (z + h) 0 - 2 * max z 0 + max (z - h) 0) / h

private def hatSlope (h z : ℝ) : ℝ := (unitStep (z + h) - 2 * unitStep z + unitStep (z - h)) / h

private def hatPairing (f fz : ℝ → ℂ) (h z : ℝ) : ℂ :=
  f z * Complex.ofReal (hatSlope h z) + fz z * Complex.ofReal (hatFn h z)

private lemma hatApprox_contDiff (h ε : ℝ) : ContDiff ℝ ∞ (hatApprox h ε) := by
  have hr := rampAt_contDiff ε
  have h1 : ContDiff ℝ ∞ (fun z => rampAt ε (z + h)) := hr.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun z => rampAt ε (z - h)) := hr.comp (contDiff_id.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun z => 2 * rampAt ε z) := contDiff_const.mul hr
  exact ((h1.sub h3).add h2).div_const h

private lemma hatApprox_hasDerivAt {h ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (hatApprox h ε)
      ((deriv rampProfile ((z + h) / ε) - 2 * deriv rampProfile (z / ε)
        + deriv rampProfile ((z - h) / ε)) / h) z := by
  have h1 : HasDerivAt (fun y => rampAt ε (y + h)) (deriv rampProfile ((z + h) / ε)) z := by
    have := (rampAt_hasDerivAt hε (z + h)).comp z ((hasDerivAt_id z).add_const h)
    rw [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun y => rampAt ε (y - h)) (deriv rampProfile ((z - h) / ε)) z := by
    have := (rampAt_hasDerivAt hε (z - h)).comp z ((hasDerivAt_id z).sub_const h)
    rw [mul_one] at this
    exact this
  exact ((h1.sub ((rampAt_hasDerivAt hε z).const_mul 2)).add h2).div_const h

private lemma deriv_hatApprox {h ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    deriv (hatApprox h ε) z = (deriv rampProfile ((z + h) / ε) - 2 * deriv rampProfile (z / ε)
        + deriv rampProfile ((z - h) / ε)) / h :=
  (hatApprox_hasDerivAt hε z).deriv

private lemma hatApprox_eq_zero {h ε z : ℝ} (hh : 0 < h) (hε : 0 < ε) (hz : z ∉ Icc (-h) (h + ε)) :
    hatApprox h ε z = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · rw [hatApprox, rampAt_of_nonpos (z := z + h) hε (by linarith),
      rampAt_of_nonpos (z := z) hε (by linarith), rampAt_of_nonpos (z := z - h) hε (by linarith)]
    simp
  · rw [hatApprox, rampAt_of_le (z := z + h) hε (by linarith),
      rampAt_of_le (z := z) hε (by linarith), rampAt_of_le (z := z - h) hε (by linarith)]
    ring

private lemma hatApprox_tsupport {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    tsupport (hatApprox h ε) ⊆ Icc (-h) (h + ε) := by
  refine closure_minimal (fun z hz => ?_) isClosed_Icc
  by_contra hc
  exact hz (hatApprox_eq_zero hh hε hc)

private lemma abs_deriv_hatApprox_le {h ε M : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hM : ∀ x, |deriv rampProfile x| ≤ M) (z : ℝ) : |deriv (hatApprox h ε) z| ≤ 4 * M / h := by
  rw [deriv_hatApprox hε, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  have a1 := abs_le.1 (hM ((z + h) / ε))
  have a2 := abs_le.1 (hM (z / ε))
  have a3 := abs_le.1 (hM ((z - h) / ε))
  exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

private lemma abs_hatApprox_le {h ε z : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hz : z ∈ Ioo (-(2 * h)) (2 * h)) : |hatApprox h ε z| ≤ 10 := by
  obtain ⟨hz1, hz2⟩ := hz
  have b1 : |z + h| ≤ 3 * h := abs_le.2 ⟨by linarith, by linarith⟩
  have b2 : |z| ≤ 2 * h := abs_le.2 ⟨by linarith, by linarith⟩
  have b3 : |z - h| ≤ 3 * h := abs_le.2 ⟨by linarith, by linarith⟩
  have a1 := abs_le.1 (le_trans (abs_rampAt_le hε (z + h)) b1)
  have a2 := abs_le.1 (le_trans (abs_rampAt_le hε z) b2)
  have a3 := abs_le.1 (le_trans (abs_rampAt_le hε (z - h)) b3)
  rw [hatApprox, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

private lemma rampAt_eventually {h : ℝ} (hh : 0 < h) (w : ℝ) :
    ∀ᶠ n : ℕ in atTop, rampAt (h / ((n : ℝ) + 2)) w = max w 0 := by
  rcases le_or_gt w 0 with hw | hw
  · exact Eventually.of_forall fun n => by
      rw [rampAt_of_nonpos (div_natCast_add_two_pos hh n) hw, max_eq_right hw]
  · filter_upwards [eventually_div_natCast_add_two_lt (δ := h) hw] with n hn
    rw [rampAt_of_le (div_natCast_add_two_pos hh n) hn.le, max_eq_left hw.le]

private lemma rampSlope_eventually {h w : ℝ} (hh : 0 < h) (hw : w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, deriv rampProfile (w / (h / ((n : ℝ) + 2))) = unitStep w := by
  rcases lt_or_gt_of_ne hw with hw | hw
  · exact Eventually.of_forall fun n => by
      rw [deriv_rampProfile_of_neg (div_neg_of_neg_of_pos hw (div_natCast_add_two_pos hh n)), unitStep,
        ite_eq_right (not_lt.2 hw.le)]
  · filter_upwards [eventually_div_natCast_add_two_lt (δ := h) hw] with n hn
    rw [deriv_rampProfile_of_one_lt ((one_lt_div (div_natCast_add_two_pos hh n)).2 hn), unitStep, ite_eq_left hw]

private lemma hatApprox_eventually {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, hatApprox h (h / ((n : ℝ) + 2)) z = hatFn h z := by
  filter_upwards [rampAt_eventually hh (z + h), rampAt_eventually hh z,
    rampAt_eventually hh (z - h)] with n h1 h2 h3
  rw [hatApprox, hatFn, h1, h2, h3]

private lemma deriv_hatApprox_eventually {h z : ℝ} (hh : 0 < h) (h1 : z + h ≠ 0) (h2 : z ≠ 0)
    (h3 : z - h ≠ 0) :
    ∀ᶠ n : ℕ in atTop, deriv (hatApprox h (h / ((n : ℝ) + 2))) z = hatSlope h z := by
  filter_upwards [rampSlope_eventually hh h1, rampSlope_eventually hh h2,
    rampSlope_eventually hh h3] with n e1 e2 e3
  rw [deriv_hatApprox (div_natCast_add_two_pos hh n), hatSlope, e1, e2, e3]

private lemma hatPairing_outer_left {f fz : ℝ → ℂ} {h z : ℝ} (hh : 0 < h) (hz : z ≤ -h) :
    hatPairing f fz h z = 0 := by
  have s1 : unitStep (z + h) = 0 := ite_eq_right (not_lt.2 (by linarith))
  have s2 : unitStep z = 0 := ite_eq_right (not_lt.2 (by linarith))
  have s3 : unitStep (z - h) = 0 := ite_eq_right (not_lt.2 (by linarith))
  have hS : hatSlope h z = 0 := by rw [hatSlope, s1, s2, s3]; ring
  have hF : hatFn h z = 0 := by
    rw [hatFn, max_eq_right (by linarith : z + h ≤ 0), max_eq_right (by linarith : z ≤ 0),
      max_eq_right (by linarith : z - h ≤ 0)]
    ring
  rw [hatPairing, hS, hF]
  simp

private lemma hatPairing_outer_right {f fz : ℝ → ℂ} {h z : ℝ} (hh : 0 < h) (hz : h < z) :
    hatPairing f fz h z = 0 := by
  have s1 : unitStep (z + h) = 1 := ite_eq_left (by linarith)
  have s2 : unitStep z = 1 := ite_eq_left (by linarith)
  have s3 : unitStep (z - h) = 1 := ite_eq_left (by linarith)
  have hS : hatSlope h z = 0 := by rw [hatSlope, s1, s2, s3]; ring
  have hF : hatFn h z = 0 := by
    rw [hatFn, max_eq_left (by linarith : (0 : ℝ) ≤ z + h), max_eq_left (by linarith : (0 : ℝ) ≤ z),
      max_eq_left (by linarith : (0 : ℝ) ≤ z - h)]
    ring
  rw [hatPairing, hS, hF]
  simp

private lemma hatPairing_lower {f fz : ℝ → ℂ} {h z : ℝ} (hh : 0 < h) (hz1 : -h < z) (hz2 : z ≤ 0) :
    hatPairing f fz h z = fz z * ((1 + z / h : ℝ) : ℂ) + f z / (h : ℂ) := by
  have hne : h ≠ 0 := hh.ne'
  have s1 : unitStep (z + h) = 1 := ite_eq_left (by linarith)
  have s2 : unitStep z = 0 := ite_eq_right (not_lt.2 hz2)
  have s3 : unitStep (z - h) = 0 := ite_eq_right (not_lt.2 (by linarith))
  have hS : hatSlope h z = 1 / h := by rw [hatSlope, s1, s2, s3]; ring
  have hF : hatFn h z = 1 + z / h := by
    rw [hatFn, max_eq_left (by linarith : (0 : ℝ) ≤ z + h), max_eq_right hz2,
      max_eq_right (by linarith : z - h ≤ 0), show z + h - 2 * 0 + 0 = z + h by ring, add_div,
      div_self hne]
    ring
  rw [hatPairing, hS, hF]
  push_cast
  ring

private lemma hatPairing_upper {f fz : ℝ → ℂ} {h z : ℝ} (hh : 0 < h) (hz1 : 0 < z) (hz2 : z ≤ h) :
    hatPairing f fz h z = fz z * ((1 - z / h : ℝ) : ℂ) - f z / (h : ℂ) := by
  have hne : h ≠ 0 := hh.ne'
  have s1 : unitStep (z + h) = 1 := ite_eq_left (by linarith)
  have s2 : unitStep z = 1 := ite_eq_left hz1
  have s3 : unitStep (z - h) = 0 := ite_eq_right (not_lt.2 (by linarith))
  have hS : hatSlope h z = -1 / h := by rw [hatSlope, s1, s2, s3]; ring
  have hF : hatFn h z = 1 - z / h := by
    rw [hatFn, max_eq_left (by linarith : (0 : ℝ) ≤ z + h), max_eq_left hz1.le,
      max_eq_right (by linarith : z - h ≤ 0), show z + h - 2 * z + 0 = h - z by ring, sub_div,
      div_self hne]
  rw [hatPairing, hS, hF]
  push_cast
  ring

private lemma abs_hatSlope_le {h : ℝ} (hh : 0 < h) (z : ℝ) : |hatSlope h z| ≤ 4 / h := by
  rw [hatSlope, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  have a1 := abs_le.1 (abs_unitStep_le_one (z + h))
  have a2 := abs_le.1 (abs_unitStep_le_one z)
  have a3 := abs_le.1 (abs_unitStep_le_one (z - h))
  exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

private lemma abs_hatFn_le {h z : ℝ} (hh : 0 < h) (hz : z ∈ Ioo (-(2 * h)) (2 * h)) :
    |hatFn h z| ≤ 10 := by
  obtain ⟨n, hn⟩ := (hatApprox_eventually hh z).exists
  rw [← hn]
  exact abs_hatApprox_le hh (div_natCast_add_two_pos hh n) hz

private lemma hatSlope_measurable (h : ℝ) : Measurable (hatSlope h) := by
  have hm := monotone_unitStep.measurable
  have h1 : Measurable fun z => unitStep (z + h) := hm.comp (measurable_id.add_const h)
  have h2 : Measurable fun z => unitStep (z - h) := hm.comp (measurable_id.sub_const h)
  have h3 : Measurable fun z => 2 * unitStep z := measurable_const.mul hm
  exact ((h1.sub h3).add h2).div_const h

private lemma hatFn_continuous (h : ℝ) : Continuous (hatFn h) := by
  unfold hatFn
  fun_prop

/-- For a weak derivative across zero, the trace from above equals the trace from below. If `h > 0`
and `HasWeakDerivOn f fz (-(2 * h)) (2 * h)`, then `upperTrace f fz h = lowerTrace f fz h`. The
proof tests the weak identity with smooth approximations of the hat function of height one on
`[-h, h]`, passes to the limit by dominated convergence, and splits the integral over `(-2h, 2h)`
into four intervals: it vanishes on the outer two and gives `lowerTrace f fz h` and
`-upperTrace f fz h` on the inner two. -/
theorem traceMatch : TraceMatchHolds := by
  intro f fz h hh hw
  -- From the hypothesis: `f` and `fz` are integrable on `Ioo (-(2 * h)) (2 * h)`, and `hweak` is
  -- the weak derivative identity for smooth test functions.
  obtain ⟨hf, hfz, hweak⟩ := hw
  obtain ⟨M, hM⟩ := deriv_rampProfile_bound
  have hf' : Integrable f (volume.restrict (Ioo (-(2 * h)) (2 * h))) := hf
  have hfz' : Integrable fz (volume.restrict (Ioo (-(2 * h)) (2 * h))) := hfz
  -- That identity for the smooth approximations `hatApprox h (h / ((n : ℝ) + 2))` of the hat
  -- function, whose supports lie in the interval (`hid`).
  have hid : ∀ n : ℕ, ∫ z in Ioo (-(2 * h)) (2 * h),
      f z * Complex.ofReal (deriv (hatApprox h (h / ((n : ℝ) + 2))) z)
      = -∫ z in Ioo (-(2 * h)) (2 * h),
        fz z * Complex.ofReal (hatApprox h (h / ((n : ℝ) + 2)) z) := by
    intro n
    have hε := div_natCast_add_two_pos hh n
    have hlt := div_natCast_add_two_lt_self hh n
    refine hweak _ (hatApprox_contDiff _ _)
      (HasCompactSupport.intro isCompact_Icc fun z hz => hatApprox_eq_zero hh hε hz) ?_
    exact (hatApprox_tsupport hh hε).trans (Icc_subset_Ioo (by linarith) (by linarith))
  -- Almost every `z` is none of the three points `-h`, `0`, `h` (`hnull`).
  have hnull : ∀ᵐ z ∂(volume.restrict (Ioo (-(2 * h)) (2 * h))),
      z + h ≠ 0 ∧ z ≠ 0 ∧ z - h ≠ 0 := by
    apply ae_restrict_of_ae
    have hfin : (volume : Measure ℝ) {-h, 0, h} = 0 := (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with z hz
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact ⟨fun e => hz.1 (by linarith), hz.2.1, fun e => hz.2.2 (by linarith)⟩
  -- The left sides of `hid` tend to the integral of `f` times `hatSlope h` (`hL`), by dominated
  -- convergence with the bound `‖f z‖ * (4 * M / h)`.
  have hL : Tendsto (fun n : ℕ => ∫ z in Ioo (-(2 * h)) (2 * h),
      f z * Complex.ofReal (deriv (hatApprox h (h / ((n : ℝ) + 2))) z))
      atTop (𝓝 (∫ z in Ioo (-(2 * h)) (2 * h), f z * Complex.ofReal (hatSlope h z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖ * (4 * M / h))
      (fun n => ?_) (hf'.norm.mul_const _) (fun n => ?_) ?_
    · exact hf'.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        ((hatApprox_contDiff _ _).continuous_deriv (by simp))).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_deriv_hatApprox_le hh (div_natCast_add_two_pos hh n) hM z)
        (norm_nonneg _)
    · filter_upwards [hnull] with z hz
      exact tendsto_const_nhds.congr'
        ((deriv_hatApprox_eventually hh hz.1 hz.2.1 hz.2.2).mono fun n hn => by simp only [hn])
  -- The integrals on the right of `hid` tend to the integral of `fz` times `hatFn h` (`hR`), with
  -- the bound `‖fz z‖ * 10`.
  have hR : Tendsto (fun n : ℕ => ∫ z in Ioo (-(2 * h)) (2 * h),
      fz z * Complex.ofReal (hatApprox h (h / ((n : ℝ) + 2)) z))
      atTop (𝓝 (∫ z in Ioo (-(2 * h)) (2 * h), fz z * Complex.ofReal (hatFn h z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖fz z‖ * 10)
      (fun n => ?_) (hfz'.norm.mul_const _) (fun n => ?_) ?_
    · exact hfz'.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        (hatApprox_contDiff _ _).continuous).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_hatApprox_le hh (div_natCast_add_two_pos hh n) hz) (norm_nonneg _)
    · exact Eventually.of_forall fun z => tendsto_const_nhds.congr'
        ((hatApprox_eventually hh z).mono fun n hn => by simp only [hn])
  -- The identity in the limit (`hlim`). So the integral of `hatPairing f fz h` over the interval is
  -- zero (`hsum`, `hG0`).
  have hlim : ∫ z in Ioo (-(2 * h)) (2 * h), f z * Complex.ofReal (hatSlope h z)
      = -∫ z in Ioo (-(2 * h)) (2 * h), fz z * Complex.ofReal (hatFn h z) :=
    tendsto_nhds_unique hL (hR.neg.congr fun n => (hid n).symm)
  have hI1 : Integrable (fun z => f z * Complex.ofReal (hatSlope h z))
      (volume.restrict (Ioo (-(2 * h)) (2 * h))) := by
    refine Integrable.mono' (hf'.norm.mul_const (4 / h)) (hf'.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp (hatSlope_measurable h)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_hatSlope_le hh z) (norm_nonneg _)
  have hI2 : Integrable (fun z => fz z * Complex.ofReal (hatFn h z))
      (volume.restrict (Ioo (-(2 * h)) (2 * h))) := by
    refine Integrable.mono' (hfz'.norm.mul_const 10) (hfz'.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (hatFn_continuous h)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_hatFn_le hh hz) (norm_nonneg _)
  have hsum : ∫ z in Ioo (-(2 * h)) (2 * h), hatPairing f fz h z = 0 := by
    simp only [hatPairing]
    rw [integral_add hI1 hI2, hlim]
    ring
  have hGi : IntervalIntegrable (hatPairing f fz h) volume (-(2 * h)) (2 * h) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 (hI1.add hI2)
  have hG0 : ∫ z in (-(2 * h))..(2 * h), hatPairing f fz h z = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    exact hsum
  have sub : ∀ a b : ℝ, -(2 * h) ≤ a → a ≤ b → b ≤ 2 * h →
      IntervalIntegrable (hatPairing f fz h) volume a b := fun a b ha hab hb =>
    hGi.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (show -(2 * h) ≤ 2 * h by linarith)]
      exact Icc_subset_Icc ha hb)
  have i1 := sub (-(2 * h)) (-h) le_rfl (by linarith) (by linarith)
  have i2 := sub (-h) 0 (by linarith) (by linarith) (by linarith)
  have i3 := sub 0 h (by linarith) hh.le (by linarith)
  have i4 := sub h (2 * h) (by linarith) (by linarith) le_rfl
  -- Split at `-h`, `0`, `h`: `hatPairing f fz h` vanishes on the outer intervals. The inner
  -- integrals are `lowerTrace f fz h` and `-upperTrace f fz h`.
  have e1 : ∫ z in (-(2 * h))..(-h), hatPairing f fz h z = 0 := by
    have : ∫ z in (-(2 * h))..(-h), hatPairing f fz h z = ∫ _ in (-(2 * h))..(-h), (0 : ℂ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => by
        rw [uIoc_of_le (show -(2 * h) ≤ -h by linarith)] at hz
        exact hatPairing_outer_left hh hz.2)
    rw [this, intervalIntegral.integral_zero]
  have e4 : ∫ z in h..(2 * h), hatPairing f fz h z = 0 := by
    have : ∫ z in h..(2 * h), hatPairing f fz h z = ∫ _ in h..(2 * h), (0 : ℂ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => by
        rw [uIoc_of_le (show h ≤ 2 * h by linarith)] at hz
        exact hatPairing_outer_right hh hz.1)
    rw [this, intervalIntegral.integral_zero]
  have e2 : ∫ z in (-h)..0, hatPairing f fz h z = lowerTrace f fz h := by
    rw [lowerTrace]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => by
      rw [uIoc_of_le (show -h ≤ 0 by linarith)] at hz
      exact hatPairing_lower hh hz.1 hz.2)
  have e3 : ∫ z in (0 : ℝ)..h, hatPairing f fz h z = -upperTrace f fz h := by
    rw [upperTrace, neg_neg]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => by
      rw [uIoc_of_le hh.le] at hz
      exact hatPairing_upper hh hz.1 hz.2)
  -- The four pieces add up to zero, which gives `upperTrace f fz h = lowerTrace f fz h`.
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans (i3.trans i4)),
    ← intervalIntegral.integral_add_adjacent_intervals i2 (i3.trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4, e1, e2, e3, e4] at hG0
  linear_combination -hG0

end Bridge

end CertCell

end Breakdown
