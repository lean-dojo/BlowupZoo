/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCell.StCornerModesOpen
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
public import NavierStokes.Unforced.FracCell.ModeWeakIdentity
public import PDE.Analysis.MeasureTheory.AlmostEverywhere
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.Topology.Compactness
public import PDE.Analysis.Topology.Continuity
public import PDE.Analysis.Topology.Limits

/-!
# Tent functions as test functions for the weak derivatives of the angular modes

The weak identities between an angular mode and its derivatives hold for smooth test functions, but
comparing traces across a corner needs a piecewise linear tent.
`Breakdown.CellCert.CellFormula.radial_tent_zero` gives this by mollification: for a quadruple with
`IsMixedWeakQuad`, the integrals of the corner integrand over the rectangles in `r ≥ 0` on both
sides of the corner sum to zero. `Breakdown.CellCert.CellFormula.height_tent_zero` is the same in
`z`, and `Breakdown.CellCert.CellFormula.modes_mixedWeak_of_parts` shows that a velocity mode of an
admissible field with its derivative modes is such a quadruple.
`NavierStokes.Unforced.FracCell.CornerIndependence` uses all three.

## Motivation

To compare the traces of a mode that two neighbouring cells compute, the weak identities
between the mode and its derivatives must be tested with piecewise linear functions. The
identities are known for smooth test functions only. Can they be extended, and are the modes
integrable up to the axis? This module proves both. It serves the analogue with fractional
dissipation, in the cell calculus; the cell layer of the unforced equations also reaches it
(question `unforced`).

## The idea

The tent function `tentFn a c b` is piecewise linear, zero outside `(a, b)` and one at `c`.
Its convolutions with smooth bumps of radius `1/(n+2)` are smooth with compact support, have
the same Lipschitz constant, converge to the tent at every point, and their derivatives
converge to the slope of the tent away from `a`, `c`, `b`. Dominated convergence carries an
identity `∫ ∂ψ · F = -∫ ψ · G` from the smooth functions to a tent times a smooth function.
For an admissible field, the velocity mode `F`, its radial and height derivative modes
`F_r`, `F_z` and the mixed mode `F_rz` satisfy four such identities for test functions
supported in `r > 0`. The functions `F`, `F_z`, `r F_r`, `r F_rz` are integrable on
`[0, R] × [-Z, Z]`, and `F_r`, `F_rz` are integrable away from the axis. For `F` this uses that
the velocity is in `L⁶`, through `t ≤ r^(-1/5) + r t⁶`. With a tent as test function, the
integral of the integrand of the corner moment, with the opposite corner switching sides at
the peak, is zero.

## Main results

* **definition** `Breakdown.FracInternal.CornerParts.tentFn`,
  `Breakdown.FracInternal.CornerParts.tentSlope`,
  `Breakdown.FracInternal.CornerParts.mollTent`: the tent, its slope and its mollifications.
* **general lemma** `Breakdown.FracInternal.CornerParts.radial_core`,
  `Breakdown.FracInternal.CornerParts.height_core`: a weak identity in `r` or in `z` on the
  half plane holds for a tent in that variable times a smooth function of the other variable.
* **definition** `Breakdown.CellCert.CellFormula.IsMixedWeakQuad`: four functions
  `F, F_r, F_z, F_rz` on the half plane with the integrability above and the four weak
  identities `∂_r F = F_r`, `∂_z F = F_z`, `∂_r F_z = F_rz`, `∂_z F_r = F_rz`.
* **definition** `Breakdown.CellCert.CellFormula.cornerTerm`: the integrand of the corner
  moment.
* **all** `Breakdown.CellCert.CellFormula.modes_mixedWeak_of_parts`: for an admissible field and a
  layout of the same order, the velocity mode of each component with its two derivative modes
  and its mixed mode is such a quadruple. Its parts are
  `Breakdown.CellCert.CellFormula.modes_weak_identities`,
  `Breakdown.CellCert.CellFormula.modes_integrable_weighted` and
  `Breakdown.CellCert.CellFormula.modes_integrable_off`.
* **general lemma** `Breakdown.CellCert.CellFormula.radial_tent_zero`,
  `Breakdown.CellCert.CellFormula.height_tent_zero`: for such a quadruple, the integral of the
  corner integrand over the two rectangles on both sides of the corner is zero.

The module has 42 further public declarations and 4 private lemmas.

## Relations

The weak identities and the integrability of the height derivative mode come from
`NavierStokes.Unforced.FracCell.ModeWeakIdentity` and
`NavierStokes.Unforced.FracCell.ModeHeightAxis`; their statements are in
`NavierStokes.Unforced.FracCell.StCornerModesOpen`. The results are used by
`NavierStokes.Unforced.FracCell.CornerIndependence`,
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts`,
`NavierStokes.Unforced.FracCell.SegmentModesGradient`,
`NavierStokes.Unforced.FracCell.SegmentModesHeight`, and in the cell layer by
`NavierStokes.Unforced.CertCell.CornerMatch`
and `NavierStokes.Unforced.CertCell.RowsMatchTrace`. The weighted integrability on
`[0, R] × [-Z, Z]` of a circle integral of a locally integrable field is
`Breakdown.FracInternal.ModeHeightAxis.weighted_int` of
`NavierStokes.Unforced.FracCell.ModeHeightAxis`, and the integrability of the velocity mode
up to the axis uses `Breakdown.FracInternal.ModeHeightAxis.vel_int` of the same module.

The module uses the shared lemmas `PDE.Analysis.integral_mul_eq_neg_of_tendsto_bounded` of
`PDE.Analysis.MeasureTheory.Integral`, and `PDE.Analysis.integrableOn_prod_of_integrableOn_fst_mul` of
`PDE.Analysis.MeasureTheory.Integrability`.

## What stays open

Nothing: the lemmas are proved as stated. The weak identities are for test functions supported
in `r > 0`; nothing is claimed for a tent whose support meets the axis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Filter Set
open scoped Topology Convolution

noncomputable section

namespace Breakdown.FracInternal.CornerParts

def tentFn (a c b x : ℝ) : ℝ := max 0 (min ((x - a) / (c - a)) ((b - x) / (b - c)))

def tentSlope (a c b x : ℝ) : ℝ := if x ∈ Icc a b then 1 / (c - (if x ≤ c then a else b)) else 0

def bumpSeq (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity, by
    have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]; linarith⟩

def mollTent (a c b : ℝ) (n : ℕ) : ℝ → ℝ :=
  (bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] tentFn a c b

lemma tent_slope (a c b : ℝ) : ∃ K : NNReal, LipschitzWith K (tentFn a c b) :=
  ⟨_, (LipschitzWith.const (0 : ℝ)).max ((lipschitzWith_sub_const_div a (c - a)).min (lipschitzWith_const_sub_div b (b - c)))⟩

lemma tent_cont (a c b : ℝ) : Continuous (tentFn a c b) := by
  obtain ⟨K, hK⟩ := tent_slope a c b
  exact hK.continuous

lemma tent_zero {a c b x : ℝ} (hac : a < c) (hcb : c < b) (hx : x ∉ Ioo a b) : tentFn a c b x = 0 := by
  unfold tentFn
  rcases le_or_gt x a with h | h
  · have : (x - a) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact max_eq_left ((min_le_left _ _).trans this)
  · have hb : b ≤ x := by
      by_contra h'
      exact hx ⟨h, lt_of_not_ge h'⟩
    have : (b - x) / (b - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact max_eq_left ((min_le_right _ _).trans this)

lemma tent_eq_on {a c b x : ℝ} (hac : a < c) (hcb : c < b) (hx : x ∈ Icc a b) :
    tentFn a c b x = (x - (if x ≤ c then a else b)) / (c - (if x ≤ c then a else b)) := by
  unfold tentFn
  have h1 : 0 < c - a := by linarith
  have h2 : 0 < b - c := by linarith
  split_ifs with h
  · have e1 : (x - a) / (c - a) ≤ 1 := by rw [div_le_one h1]; linarith
    have e2 : 1 ≤ (b - x) / (b - c) := by rw [le_div_iff₀ h2]; linarith
    have e3 : 0 ≤ (x - a) / (c - a) := div_nonneg (by linarith [hx.1]) h1.le
    rw [min_eq_left (e1.trans e2), max_eq_right e3]
  · push Not at h
    have e1 : 1 ≤ (x - a) / (c - a) := by rw [le_div_iff₀ h1]; linarith
    have e2 : (b - x) / (b - c) ≤ 1 := by rw [div_le_one h2]; linarith
    have e3 : 0 ≤ (b - x) / (b - c) := div_nonneg (by linarith [hx.2]) h2.le
    rw [min_eq_right (e2.trans e1), max_eq_right e3]
    rw [show (x - b) / (c - b) = (b - x) / (b - c) by
      rw [show x - b = -(b - x) by ring, show c - b = -(b - c) by ring, neg_div_neg_eq]]

lemma tent_local {a c b x : ℝ} (hac : a < c) (hcb : c < b) (ha : x ≠ a) (hc : x ≠ c) (hb : x ≠ b) :
    ∃ δ > 0, ∃ m : ℝ, ∀ y ∈ Metric.ball x δ, tentFn a c b y = m + tentSlope a c b x * y := by
  rcases lt_or_gt_of_ne ha with h1 | h1
  · refine ⟨a - x, by linarith, 0, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' : y < a := by linarith [(abs_lt.1 hy).2]
    have hs : tentSlope a c b x = 0 := by
      unfold tentSlope; rw [ite_eq_right]; intro hm; linarith [hm.1]
    rw [hs, tent_zero hac hcb (fun hm => by linarith [hm.1])]; ring
  rcases lt_or_gt_of_ne hc with h2 | h2
  · refine ⟨min (x - a) (c - x), lt_min (by linarith) (by linarith), -a / (c - a), fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy1 := (abs_lt.1 hy)
    have l1 := min_le_left (x - a) (c - x)
    have l2 := min_le_right (x - a) (c - x)
    have hyI : y ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hyc : y ≤ c := by linarith
    have hxI : x ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hs : tentSlope a c b x = 1 / (c - a) := by
      unfold tentSlope; rw [ite_eq_left hxI, ite_eq_left h2.le]
    rw [hs, tent_eq_on hac hcb hyI, ite_eq_left hyc]
    have : c - a ≠ 0 := by linarith
    field_simp; ring
  rcases lt_or_gt_of_ne hb with h3 | h3
  · refine ⟨min (x - c) (b - x), lt_min (by linarith) (by linarith), b / (b - c), fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy1 := (abs_lt.1 hy)
    have l1 := min_le_left (x - c) (b - x)
    have l2 := min_le_right (x - c) (b - x)
    have hyI : y ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hyc : ¬ y ≤ c := by push Not; linarith
    have hxI : x ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hs : tentSlope a c b x = 1 / (c - b) := by
      unfold tentSlope; rw [ite_eq_left hxI, ite_eq_right (by push Not; exact h2)]
    rw [hs, tent_eq_on hac hcb hyI, ite_eq_right hyc]
    have : c - b ≠ 0 := by linarith
    have : b - c ≠ 0 := by linarith
    field_simp; ring
  · refine ⟨x - b, by linarith, 0, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' : b < y := by linarith [(abs_lt.1 hy).1]
    have hs : tentSlope a c b x = 0 := by
      unfold tentSlope; rw [ite_eq_right]; intro hm; linarith [hm.2]
    rw [hs, tent_zero hac hcb (fun hm => by linarith [hm.2])]; ring

lemma bump_rOut (n : ℕ) : (bumpSeq n).rOut = 1 / ((n : ℝ) + 2) := rfl

lemma moll_apply (a c b : ℝ) (n : ℕ) (x : ℝ) :
    mollTent a c b n x = ∫ t, (bumpSeq n).normed volume t * tentFn a c b (x - t) := by
  simp [mollTent, convolution_def]

lemma bump_mul_int (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t => (bumpSeq n).normed volume t * g t) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (bumpSeq n).continuous_normed.mul hg
  · exact (bumpSeq n).hasCompactSupport_normed.mul_right

lemma moll_smooth (a c b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mollTent a c b n) :=
  (bumpSeq n).hasCompactSupport_normed.contDiff_convolution_left _ (bumpSeq n).contDiff_normed
    (tent_cont a c b).locallyIntegrable

lemma moll_slope (a c b : ℝ) {K : NNReal} (hK : LipschitzWith K (tentFn a c b)) (n : ℕ) :
    LipschitzWith K (mollTent a c b n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have i1 := bump_mul_int n (g := fun t => tentFn a c b (x - t)) ((tent_cont a c b).comp (continuous_sub_left x))
  have i2 := bump_mul_int n (g := fun t => tentFn a c b (y - t)) ((tent_cont a c b).comp (continuous_sub_left y))
  rw [Real.dist_eq, moll_apply, moll_apply, ← integral_sub i1 i2]
  have hb : ∀ t, |(bumpSeq n).normed volume t * tentFn a c b (x - t)
      - (bumpSeq n).normed volume t * tentFn a c b (y - t)| ≤ (bumpSeq n).normed volume t * (K * |x - y|) := by
    intro t
    rw [← mul_sub, abs_mul, abs_of_nonneg ((bumpSeq n).nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ ((bumpSeq n).nonneg_normed t)
    have := hK.dist_le_mul (x - t) (y - t)
    rw [Real.dist_eq, Real.dist_eq, show x - t - (y - t) = x - y by ring] at this
    exact this
  calc |∫ t, ((bumpSeq n).normed volume t * tentFn a c b (x - t)
        - (bumpSeq n).normed volume t * tentFn a c b (y - t))|
      ≤ ∫ t, (bumpSeq n).normed volume t * (K * |x - y|) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((bumpSeq n).integrable_normed.mul_const _) ?_
        exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hb t
    _ = K * |x - y| := by rw [integral_mul_const, (bumpSeq n).integral_normed, one_mul]
    _ = K * dist x y := by rw [Real.dist_eq]

lemma moll_zero_of (a c b : ℝ) (hac : a < c) (hcb : c < b) (n : ℕ) (x : ℝ)
    (hx : x ∉ Ioo (a - 1 / ((n : ℝ) + 2)) (b + 1 / ((n : ℝ) + 2))) : mollTent a c b n x = 0 := by
  rw [moll_apply]
  have : ∀ t, (bumpSeq n).normed volume t * tentFn a c b (x - t) = 0 := by
    intro t
    by_cases ht : (bumpSeq n).normed volume t = 0
    · rw [ht, zero_mul]
    · have hts : t ∈ Function.support ((bumpSeq n).normed volume) := ht
      rw [(bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, bump_rOut] at hts
      have h1 := abs_lt.1 hts
      rw [tent_zero hac hcb, mul_zero]
      intro hm
      exact hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
  simp [this]

lemma moll_vanish (a c b : ℝ) (hac : a < c) (hcb : c < b) (n : ℕ) (x : ℝ)
    (hx : x ∉ Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1))) :
    mollTent a c b n x = 0 ∧ deriv (mollTent a c b n) x = 0 := by
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  have hU : IsOpen (Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)))ᶜ := isClosed_Icc.isOpen_compl
  have hz : ∀ y ∈ (Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)))ᶜ, mollTent a c b n y = 0 := by
    intro y hy
    refine moll_zero_of a c b hac hcb n y fun hm => hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
  refine ⟨hz x hx, ?_⟩
  have hev : mollTent a c b n =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hz
  rw [hev.deriv_eq, deriv_const]

lemma rOut_tendsto : Tendsto (fun n : ℕ => (bumpSeq n).rOut) atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma moll_tendsto (a c b x : ℝ) : Tendsto (fun n => mollTent a c b n x) atTop (𝓝 (tentFn a c b x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous rOut_tendsto (tent_cont a c b) x

lemma moll_deriv_tendsto {a c b x : ℝ} (hac : a < c) (hcb : c < b) (ha : x ≠ a) (hc : x ≠ c) (hb : x ≠ b) :
    Tendsto (fun n => deriv (mollTent a c b n) x) atTop (𝓝 (tentSlope a c b x)) := by
  obtain ⟨δ, hδ, m, hm⟩ := tent_local hac hcb ha hc hb
  set s := tentSlope a c b x
  have hev : ∀ᶠ n in atTop, (bumpSeq n).rOut < δ / 2 := rOut_tendsto.eventually (gt_mem_nhds (by linarith))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  set ρ := (bumpSeq n).normed volume
  have hρi : Integrable ρ := (bumpSeq n).integrable_normed
  have htρ : Integrable (fun t => t * ρ t) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_id.mul (bumpSeq n).continuous_normed) ?_
    exact (bumpSeq n).hasCompactSupport_normed.mul_left
  have hloc : ∀ y ∈ Metric.ball x (δ / 2), mollTent a c b n y = (m + s * y) - s * ∫ t, t * ρ t := by
    intro y hy
    rw [moll_apply]
    have e : ∀ t, ρ t * tentFn a c b (y - t) = (m + s * y) * ρ t - s * (t * ρ t) := by
      intro t
      by_cases ht : ρ t = 0
      · rw [ht]; ring
      · have hts : t ∈ Function.support ρ := ht
        rw [(bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hts
        have hyt : y - t ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
          calc |y - t - x| ≤ |y - x| + |t| := by
                rw [show y - t - x = (y - x) + (-t) by ring]
                exact (abs_add_le _ _).trans (by rw [abs_neg])
            _ < δ := by linarith
        rw [hm _ hyt]; ring
    rw [show (∫ t, (bumpSeq n).normed volume t * tentFn a c b (y - t)) = ∫ t, ((m + s * y) * ρ t - s * (t * ρ t))
      from integral_congr_ae (Eventually.of_forall e)]
    rw [integral_sub (hρi.const_mul _) (htρ.const_mul _), integral_const_mul, integral_const_mul,
      (bumpSeq n).integral_normed, mul_one]
  have hev2 : mollTent a c b n =ᶠ[𝓝 x] fun y => (m + s * y) - s * ∫ t, t * ρ t :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (by linarith)) hloc
  rw [hev2.deriv_eq]
  have hd : HasDerivAt (fun y => (m + s * y) - s * ∫ t, t * ρ t) s x := by
    have := ((hasDerivAt_id x).const_mul s).const_add m
    simpa using this.sub_const (s * ∫ t, t * ρ t)
  exact hd.deriv.symm


lemma fderiv_prod_apply {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 * g q.2) p (1, 0) = deriv f p.1 * g p.2 ∧
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 * g q.2) p (0, 1) = f p.1 * deriv g p.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => f q.1) (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hf p.1).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => g q.2) (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hg p.2).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => f q.1 * g q.2) _ p := h1.mul h2
  rw [h3.fderiv]
  constructor <;> simp; ring

lemma moll_bound {a c b : ℝ} (hac : a < c) (hcb : c < b) {K : NNReal} (hK : LipschitzWith K (tentFn a c b))
    (n : ℕ) (x : ℝ) : |mollTent a c b n x| ≤ K * (b - a + 2) ∧ |deriv (mollTent a c b n) x| ≤ K := by
  have hL := moll_slope a c b hK n
  refine ⟨?_, by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hL⟩
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hK0 : (0 : ℝ) ≤ K := K.2
  by_cases hx : x ∈ Icc (a - 1) (b + 1)
  · have hz : mollTent a c b n (b + 1) = 0 :=
      moll_zero_of a c b hac hcb n _ fun hm => by linarith [hm.2]
    have := hL.dist_le_mul x (b + 1)
    rw [Real.dist_eq, Real.dist_eq, hz, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · rw [(moll_vanish a c b hac hcb n x fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩).1, abs_zero]
    have : 0 ≤ b - a + 2 := by linarith
    positivity

lemma moll_hasCompactSupport {a c b : ℝ} (hac : a < c) (hcb : c < b) (n : ℕ) :
    HasCompactSupport (mollTent a c b n) :=
  HasCompactSupport.intro (isCompact_Icc (a := a - 1 / ((n : ℝ) + 1)) (b := b + 1 / ((n : ℝ) + 1)))
    fun x hx => (moll_vanish a c b hac hcb n x hx).1

theorem radial_core {F G : ℝ × ℝ → ℂ}
    (hF : ∀ δ R Z : ℝ, 0 < δ → IntegrableOn F (Icc δ R ×ˢ Icc (-Z) Z))
    (hG : ∀ δ R Z : ℝ, 0 < δ → IntegrableOn G (Icc δ R ×ˢ Icc (-Z) Z))
    (hw : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * G p)
    {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∫ p, ((tentSlope a c b p.1 * χ p.2 : ℝ) : ℂ) * F p = -∫ p, ((tentFn a c b p.1 * χ p.2 : ℝ) : ℂ) * G p := by
  obtain ⟨Z, hZ⟩ := exists_eq_zero_of_notMem_Icc_neg hχc
  obtain ⟨K, hK⟩ := tent_slope a c b
  obtain ⟨Cχ, hCχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  set S := Icc (a / 2) (b + 1) ×ˢ Icc (-Z) Z
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hev := eventually_one_div_add_one_le (show 0 < min (a / 2) 1 by positivity)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  refine integral_mul_eq_neg_of_tendsto_bounded hS (hF _ _ _ (by positivity)) (hG _ _ _ (by positivity))
    (fun n p => deriv (mollTent a c b n) p.1 * χ p.2) (fun n p => mollTent a c b n p.1 * χ p.2)
    (fun p => tentSlope a c b p.1 * χ p.2) (fun p => tentFn a c b p.1 * χ p.2)
    (max (K : ℝ) (K * (b - a + 2)) * Cχ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (((moll_smooth a c b n).continuous_deriv (by simp)).comp continuous_fst).mul
      (hχ.continuous.comp continuous_snd)
  · intro n
    exact ((moll_smooth a c b n).continuous.comp continuous_fst).mul (hχ.continuous.comp continuous_snd)
  · filter_upwards [hev] with n hn p hp
    have hn1 := (min_le_left _ _).trans' hn
    have hn2 := (min_le_right _ _).trans' hn
    rcases not_and_or.1 (show ¬ (p.1 ∈ Icc (a / 2) (b + 1) ∧ p.2 ∈ Icc (-Z) Z) from hp) with h | h
    · have hv := moll_vanish a c b hac hcb n p.1 fun hm => h ⟨by linarith [hm.1], by linarith [hm.2]⟩
      simp [hv.1, hv.2]
    · simp [hZ _ h]
  · intro p hp
    rcases not_and_or.1 (show ¬ (p.1 ∈ Icc (a / 2) (b + 1) ∧ p.2 ∈ Icc (-Z) Z) from hp) with h | h
    · have h1 : p.1 ∉ Icc a b := fun hm => h ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have h2 : tentSlope a c b p.1 = 0 := by unfold tentSlope; rw [ite_eq_right h1]
      rw [h2, tent_zero hac hcb (fun hm => h1 ⟨hm.1.le, hm.2.le⟩)]; simp
    · simp [hZ _ h]
  · intro n p
    have hb := moll_bound hac hcb hK n p.1
    have hc := hCχ p.2
    rw [Real.norm_eq_abs] at hc
    constructor
    · rw [abs_mul]
      exact mul_le_mul (hb.2.trans (le_max_left _ _)) hc (abs_nonneg _) ((le_max_left _ _).trans' K.2)
    · rw [abs_mul]
      exact mul_le_mul (hb.1.trans (le_max_right _ _)) hc (abs_nonneg _) ((le_max_left _ _).trans' K.2)
  · filter_upwards [ae_fst_ne a, ae_fst_ne c, ae_fst_ne b] with p h1 h2 h3
    exact (moll_deriv_tendsto hac hcb h1 h2 h3).mul_const _
  · intro p
    exact (moll_tendsto a c b p.1).mul_const _
  · filter_upwards [hev] with n hn
    have hn1 := (min_le_left _ _).trans' hn
    have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => mollTent a c b n q.1 * χ q.2) :=
      ((moll_smooth a c b n).comp contDiff_fst).mul (hχ.comp contDiff_snd)
    have hcs : HasCompactSupport (fun q : ℝ × ℝ => mollTent a c b n q.1 * χ q.2) := by
      refine HasCompactSupport.intro ((moll_hasCompactSupport hac hcb n).isCompact.prod hχc.isCompact) ?_
      intro q hq
      rcases not_and_or.1 (show ¬ (q.1 ∈ tsupport (mollTent a c b n) ∧ q.2 ∈ tsupport χ) from hq) with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    have hpos : ∀ q ∈ tsupport (fun q : ℝ × ℝ => mollTent a c b n q.1 * χ q.2), 0 < q.1 := by
      intro q hq
      have hsub : tsupport (fun q : ℝ × ℝ => mollTent a c b n q.1 * χ q.2) ⊆
          Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) ×ˢ univ := by
        refine closure_minimal ?_ (isClosed_Icc.prod isClosed_univ)
        intro r hr
        refine ⟨?_, trivial⟩
        by_contra hm
        exact hr (by simp [(moll_vanish a c b hac hcb n r.1 hm).1])
      have := (hsub hq).1.1
      linarith
    have hfd := fun q => fderiv_prod_apply ((moll_smooth a c b n).differentiable (by simp))
      (hχ.differentiable (by simp)) q
    have := hw _ hsm hcs hpos
    simp only [(hfd _).1] at this
    exact this

theorem height_core {F G : ℝ × ℝ → ℂ}
    (hF : ∀ δ R Z : ℝ, 0 < δ → IntegrableOn F (Icc δ R ×ˢ Icc (-Z) Z))
    (hG : ∀ δ R Z : ℝ, 0 < δ → IntegrableOn G (Icc δ R ×ˢ Icc (-Z) Z))
    (hw : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * G p)
    {a c b : ℝ} (hac : a < c) (hcb : c < b) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχp : ∀ r ∈ tsupport χ, 0 < r) :
    ∫ p, ((χ p.1 * tentSlope a c b p.2 : ℝ) : ℂ) * F p = -∫ p, ((χ p.1 * tentFn a c b p.2 : ℝ) : ℂ) * G p := by
  obtain ⟨δ, hδ, R, hR⟩ := exists_pos_eq_zero_of_notMem_Icc hχc hχp
  obtain ⟨K, hK⟩ := tent_slope a c b
  obtain ⟨Cχ, hCχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  set Z := |a| + |b| + 1
  have hZd : Z = |a| + |b| + 1 := rfl
  set S := Icc δ R ×ˢ Icc (-Z) Z
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hZ1 : ∀ n : ℕ, ∀ z, z ∉ Icc (-Z) Z → z ∉ Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) := by
    intro n z hz hm
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact hz ⟨by linarith [hm.1, neg_abs_le a, abs_nonneg b], by linarith [hm.2, le_abs_self b, abs_nonneg a]⟩
  refine integral_mul_eq_neg_of_tendsto_bounded hS (hF _ _ _ hδ) (hG _ _ _ hδ)
    (fun n p => χ p.1 * deriv (mollTent a c b n) p.2) (fun n p => χ p.1 * mollTent a c b n p.2)
    (fun p => χ p.1 * tentSlope a c b p.2) (fun p => χ p.1 * tentFn a c b p.2)
    (Cχ * max (K : ℝ) (K * (b - a + 2))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (hχ.continuous.comp continuous_fst).mul
      (((moll_smooth a c b n).continuous_deriv (by simp)).comp continuous_snd)
  · intro n
    exact (hχ.continuous.comp continuous_fst).mul ((moll_smooth a c b n).continuous.comp continuous_snd)
  · refine Eventually.of_forall fun n p hp => ?_
    rcases not_and_or.1 (show ¬ (p.1 ∈ Icc δ R ∧ p.2 ∈ Icc (-Z) Z) from hp) with h | h
    · simp [hR _ h]
    · have hv := moll_vanish a c b hac hcb n p.2 (hZ1 n _ h)
      simp [hv.1, hv.2]
  · intro p hp
    rcases not_and_or.1 (show ¬ (p.1 ∈ Icc δ R ∧ p.2 ∈ Icc (-Z) Z) from hp) with h | h
    · simp [hR _ h]
    · have h1 : p.2 ∉ Icc a b := fun hm =>
        h ⟨by linarith [hm.1, neg_abs_le a, abs_nonneg b], by linarith [hm.2, le_abs_self b, abs_nonneg a]⟩
      have h2 : tentSlope a c b p.2 = 0 := by unfold tentSlope; rw [ite_eq_right h1]
      rw [h2, tent_zero hac hcb (fun hm => h1 ⟨hm.1.le, hm.2.le⟩)]; simp
  · intro n p
    have hb := moll_bound hac hcb hK n p.2
    have hc := hCχ p.1
    rw [Real.norm_eq_abs] at hc
    constructor
    · rw [abs_mul]
      exact mul_le_mul hc (hb.2.trans (le_max_left _ _)) (abs_nonneg _) hCχ0
    · rw [abs_mul]
      exact mul_le_mul hc (hb.1.trans (le_max_right _ _)) (abs_nonneg _) hCχ0
  · filter_upwards [ae_snd_ne a, ae_snd_ne c, ae_snd_ne b] with p h1 h2 h3
    exact (moll_deriv_tendsto hac hcb h1 h2 h3).const_mul _
  · intro p
    exact (moll_tendsto a c b p.2).const_mul _
  · refine Eventually.of_forall fun n => ?_
    have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => χ q.1 * mollTent a c b n q.2) :=
      (hχ.comp contDiff_fst).mul ((moll_smooth a c b n).comp contDiff_snd)
    have hcs : HasCompactSupport (fun q : ℝ × ℝ => χ q.1 * mollTent a c b n q.2) := by
      refine HasCompactSupport.intro (hχc.isCompact.prod (moll_hasCompactSupport hac hcb n).isCompact) ?_
      intro q hq
      rcases not_and_or.1 (show ¬ (q.1 ∈ tsupport χ ∧ q.2 ∈ tsupport (mollTent a c b n)) from hq) with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    have hpos : ∀ q ∈ tsupport (fun q : ℝ × ℝ => χ q.1 * mollTent a c b n q.2), 0 < q.1 := by
      intro q hq
      have hsub : tsupport (fun q : ℝ × ℝ => χ q.1 * mollTent a c b n q.2) ⊆ tsupport χ ×ˢ univ := by
        refine closure_minimal ?_ ((isClosed_tsupport χ).prod isClosed_univ)
        intro r hr
        refine ⟨subset_tsupport _ ?_, trivial⟩
        intro h0
        exact hr (by simp [h0])
      exact hχp _ (hsub hq).1
    have hfd := fun q => fderiv_prod_apply (hχ.differentiable (by simp))
      ((moll_smooth a c b n).differentiable (by simp)) q
    have := hw _ hsm hcs hpos
    simp only [(hfd _).2] at this
    exact this

lemma tentSlope_meas (a c b : ℝ) : Measurable (tentSlope a c b) := by
  have e : tentSlope a c b = fun x => if x ∈ Icc a b then (if x ≤ c then 1 / (c - a) else 1 / (c - b)) else 0 := by
    funext x; unfold tentSlope; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite measurableSet_Icc
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)
    measurable_const

lemma tentSlope_bound (a c b x : ℝ) : |tentSlope a c b x| ≤ |1 / (c - a)| + |1 / (c - b)| := by
  unfold tentSlope
  have e1 := inv_nonneg.2 (abs_nonneg (c - a))
  have e2 := inv_nonneg.2 (abs_nonneg (c - b))
  split_ifs <;> simp; linarith

lemma tentFn_bound {a c b : ℝ} (hac : a < c) (hcb : c < b) : ∃ C, ∀ x, |tentFn a c b x| ≤ C := by
  have hcs : HasCompactSupport (tentFn a c b) :=
    HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
      fun x hx => tent_zero hac hcb fun hm => hx ⟨hm.1.le, hm.2.le⟩
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous (tent_cont a c b)
  exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩

lemma tent_out {a c b x : ℝ} (hac : a < c) (hcb : c < b) (hx : x ∉ Icc a b) :
    tentSlope a c b x = 0 ∧ tentFn a c b x = 0 := by
  refine ⟨by unfold tentSlope; rw [ite_eq_right hx], tent_zero hac hcb fun hm => hx ⟨hm.1.le, hm.2.le⟩⟩

end Breakdown.FracInternal.CornerParts

namespace Breakdown.FracInternal.CornerModes

open Set Real
open Breakdown.SteadyCert Breakdown.CellCert Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem third_eq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeThird m n H a 0 2 p = gradMode m n (fun y => H y axialUnit) a 0 p := rfl

end Breakdown.FracInternal.CornerModes

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem modes_integrable_height_axis_of (h : ModeHeightAxisStatement) {k N : ℕ} (c : FracCellData k N)
    (x : FieldTuple k) (hx : IsAdmissible c x) (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3)
    (R Z : ℝ) :
    IntegrableOn (L.gradModeOf n x a 2) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) :=
  h L.order x.1 x.2.1 x.2.2.1 (by rw [hL]; exact hx.1) n a R Z

theorem modes_weak_identities_of (h : ModeWeakIdentityStatement) {k N : ℕ} (c : FracCellData k N)
    (x : FieldTuple k) (hx : IsAdmissible c x) (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hpos : ∀ p ∈ tsupport ψ, 0 < p.1) :
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * L.velMode n x a p = -∫ p, (ψ p : ℂ) * L.gradModeOf n x a 0 p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * L.velMode n x a p = -∫ p, (ψ p : ℂ) * L.gradModeOf n x a 2 p) ∧
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * L.gradModeOf n x a 2 p =
      -∫ p, (ψ p : ℂ) * L.secondModeOf n x a 0 2 p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * L.gradModeOf n x a 0 p =
      -∫ p, (ψ p : ℂ) * L.secondModeOf n x a 0 2 p) :=
  h L.order x.1 x.2.1 x.2.2.1 (by rw [hL]; exact hx.1) n a ψ hψ hc hpos


open Breakdown.FracInternal.CornerModes LowEntry.Internal in
theorem modes_integrable_weighted {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) (R Z : ℝ) :
    IntegrableOn (L.velMode n x a) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧
    IntegrableOn (fun p => (p.1 : ℂ) * L.gradModeOf n x a 0 p) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧
    IntegrableOn (fun p => (p.1 : ℂ) * L.secondModeOf n x a 0 2 p) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) := by
  have hs : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL]; exact hx.1
  refine ⟨?_, ?_, ?_⟩
  · have h := Breakdown.FracInternal.ModeHeightAxis.vel_int R Z hs.velocity_six (velKernel L.order n a) (velKernel_cont L.order n a)
      (velKernel_bound L.order n a)
    have e : L.velMode n x a = fun p => (1 / (2 * Real.pi) : ℂ) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, velKernel L.order n a θ (x.1 (cylPoint p.1 θ p.2)) := by
      funext p
      exact modeVec_eq L.order n x.1 a p
    rw [e]
    exact h.const_mul _
  · have hG := SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two
    have h := Breakdown.FracInternal.ModeHeightAxis.weighted_int R Z (hG.locallyIntegrable (by norm_num)) (gradKernel L.order n a 0)
      (gradKernel_cont L.order n a 0) (gradKernel_bound L.order n a 0)
    have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * L.gradModeOf n x a 0 p) = fun p => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          gradKernel L.order n a 0 θ (x.2.1 (cylPoint p.1 θ p.2))) := by
      funext p
      rw [show L.gradModeOf n x a 0 p = gradMode L.order n x.2.1 a 0 p from rfl, gradMode_eq]
      ring
    rw [e]
    exact h.const_mul _
  · have hG := SteadyCert.memLp_grad (CellAnalysis.ax_meas hs.measurable_second) (CellAnalysis.axial_sq hs.measurable_second hs.second_two)
    have h := Breakdown.FracInternal.ModeHeightAxis.weighted_int R Z (hG.locallyIntegrable (by norm_num)) (gradKernel L.order n a 0)
      (gradKernel_cont L.order n a 0) (gradKernel_bound L.order n a 0)
    have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x a 0 2 p) = fun p => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          gradKernel L.order n a 0 θ (x.2.2.1 (cylPoint p.1 θ p.2) axialUnit)) := by
      funext p
      rw [show L.secondModeOf n x a 0 2 p = modeThird L.order n x.2.2.1 a 0 2 p from rfl, third_eq,
        gradMode_eq]
      ring
    rw [e]
    exact h.const_mul _

theorem modes_integrable_height_axis {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) (R Z : ℝ) :
    IntegrableOn (L.gradModeOf n x a 2) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) :=
  modes_integrable_height_axis_of modeHeightAxis c x hx L hL n a R Z

open Breakdown.FracInternal.CornerModes LowEntry.Internal in
theorem modes_integrable_off {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) (δ R Z : ℝ) (hδ : 0 < δ) :
    IntegrableOn (L.gradModeOf n x a 0) (Set.Icc δ R ×ˢ Set.Icc (-Z) Z) ∧
    IntegrableOn (L.secondModeOf n x a 0 2) (Set.Icc δ R ×ˢ Set.Icc (-Z) Z) := by
  have hs : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL]; exact hx.1
  have hw := modes_integrable_weighted c x hx L hL n a R Z
  refine ⟨integrableOn_prod_of_integrableOn_fst_mul δ R Z hδ hw.2.1 ?_, integrableOn_prod_of_integrableOn_fst_mul δ R Z hδ hw.2.2 ?_⟩
  · have h := (CellAnalysis.kmeas hs.measurable_gradient (gradKernel L.order n a 0) (gradKernel_cont L.order n a 0)).const_mul
      (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    exact (gradMode_eq L.order n x.2.1 a 0 p).symm
  · have h := (CellAnalysis.kmeas (CellAnalysis.ax_meas hs.measurable_second) (gradKernel L.order n a 0)
      (gradKernel_cont L.order n a 0)).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    exact (gradMode_eq L.order n (fun y => x.2.2.1 y axialUnit) a 0 p).symm

theorem modes_weak_identities {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hpos : ∀ p ∈ tsupport ψ, 0 < p.1) :
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * L.velMode n x a p = -∫ p, (ψ p : ℂ) * L.gradModeOf n x a 0 p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * L.velMode n x a p = -∫ p, (ψ p : ℂ) * L.gradModeOf n x a 2 p) ∧
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * L.gradModeOf n x a 2 p =
      -∫ p, (ψ p : ℂ) * L.secondModeOf n x a 0 2 p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * L.gradModeOf n x a 0 p =
      -∫ p, (ψ p : ℂ) * L.secondModeOf n x a 0 2 p) :=
  modes_weak_identities_of modeWeakIdentity c x hx L hL n a ψ hψ hc hpos

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Breakdown.FracInternal.CornerParts

/-- The condition on four functions `F`, `Fr`, `Fz`, `Frz` of `(r, z)` that the weak identities
`∂_r F = Fr`, `∂_z F = Fz`, `∂_r Fz = Frz`, `∂_z Fr = Frz` hold. They are tested with smooth `ψ`
with compact support in `r > 0`. Also `F`, `Fz`, `r Fr` and `r Frz` are integrable on every
`[0, R] × [-Z, Z]`, and `Fr`, `Frz` on every `[δ, R] × [-Z, Z]` with `δ > 0`. -/
def IsMixedWeakQuad (F Fr Fz Frz : ℝ × ℝ → ℂ) : Prop :=
  (∀ R Z : ℝ, IntegrableOn F (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧ IntegrableOn Fz (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧
      IntegrableOn (fun p => (p.1 : ℂ) * Fr p) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧
      IntegrableOn (fun p => (p.1 : ℂ) * Frz p) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z)) ∧
  (∀ δ R Z : ℝ, 0 < δ → IntegrableOn Fr (Set.Icc δ R ×ˢ Set.Icc (-Z) Z) ∧
      IntegrableOn Frz (Set.Icc δ R ×ˢ Set.Icc (-Z) Z)) ∧
  (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * Fr p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * Fz p) ∧
    (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * Fz p = -∫ p, (ψ p : ℂ) * Frz p) ∧
    (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * Fr p = -∫ p, (ψ p : ℂ) * Frz p))

theorem modes_mixedWeak_of_parts {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) :
    IsMixedWeakQuad (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
      (L.secondModeOf n x a 0 2) :=
  ⟨fun R Z => ⟨(modes_integrable_weighted c x hx L hL n a R Z).1,
      modes_integrable_height_axis c x hx L hL n a R Z,
      (modes_integrable_weighted c x hx L hL n a R Z).2.1, (modes_integrable_weighted c x hx L hL n a R Z).2.2⟩,
    fun δ R Z hδ => modes_integrable_off c x hx L hL n a δ R Z hδ,
    fun ψ hψ hc hpos => modes_weak_identities c x hx L hL n a ψ hψ hc hpos⟩

/-- The integrand of the corner moment `cornerMoment cr orr cz oz F Fr Fz Frz` at a point `(r, z)`.
It is `(F + (z - oz) Fz + (r - orr) Fr + (r - orr) (z - oz) Frz) / ((cr - orr) (cz - oz))`. -/
def cornerTerm (cr orr cz oz : ℝ) (F Fr Fz Frz : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (((1 / (cr - orr) : ℝ)) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * F p
    + (((1 / (cr - orr) : ℝ)) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Fz p
    + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * Fr p
    + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Frz p

private lemma quad_F {F Fr Fz Frz : ℝ × ℝ → ℂ} (h : IsMixedWeakQuad F Fr Fz Frz) (δ R Z : ℝ) (hδ : 0 < δ) :
    IntegrableOn F (Set.Icc δ R ×ˢ Set.Icc (-Z) Z) ∧ IntegrableOn Fz (Set.Icc δ R ×ˢ Set.Icc (-Z) Z) := by
  have hs : Set.Icc δ R ×ˢ Set.Icc (-Z) Z ⊆ Set.Icc 0 R ×ˢ Set.Icc (-Z) Z :=
    Set.prod_mono (Set.Icc_subset_Icc_left hδ.le) le_rfl
  exact ⟨(h.1 R Z).1.mono_set hs, (h.1 R Z).2.1.mono_set hs⟩

theorem height_tent_zero {F Fr Fz Frz : ℝ × ℝ → ℂ} (h : IsMixedWeakQuad F Fr Fz Frz)
    {cr orr cz a b : ℝ} (_hcr : 0 < cr) (hr : 0 ≤ min cr orr) (_hrc : orr ≠ cr) (hac : a < cz) (hcb : cz < b) :
    ∫ p in Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc a b,
      cornerTerm cr orr cz (if p.2 ≤ cz then a else b) F Fr Fz Frz p = 0 := by
  set lo := min cr orr
  set hi := max cr orr
  have hmeas : MeasurableSet (Set.Icc lo hi ×ˢ Set.Icc a b) := measurableSet_Icc.prod measurableSet_Icc
  set Φ : ℝ × ℝ → ℂ := fun p =>
    (((1 / (cr - orr) : ℝ)) : ℂ) * (((tentSlope a cz b p.2 : ℝ) : ℂ) * F p + ((tentFn a cz b p.2 : ℝ) : ℂ) * Fz p)
    + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) *
      (((tentSlope a cz b p.2 : ℝ) : ℂ) * Fr p + ((tentFn a cz b p.2 : ℝ) : ℂ) * Frz p) with hΦ
  have heq : Set.EqOn (fun p => cornerTerm cr orr cz (if p.2 ≤ cz then a else b) F Fr Fz Frz p) Φ
      (Set.Icc lo hi ×ˢ Set.Icc a b) := by
    intro p hp
    have hz := hp.2
    simp only [cornerTerm, hΦ]
    rw [tent_eq_on hac hcb hz]
    unfold tentSlope
    rw [ite_eq_left hz]
    ring
  by_cases hI : IntegrableOn (fun p => cornerTerm cr orr cz (if p.2 ≤ cz then a else b) F Fr Fz Frz p)
      (Set.Icc lo hi ×ˢ Set.Icc a b)
  swap
  · exact integral_undef hI
  rw [setIntegral_congr_fun hmeas heq]
  refine setIntegral_Icc_prod_eq_zero_of_contDiff (hI.congr_fun heq hmeas) ?_
  intro χ hχs hχc hχt
  have hχp : ∀ r ∈ tsupport χ, 0 < r := fun r hm => lt_of_le_of_lt hr (hχt hm).1
  obtain ⟨δ, hδ, R, hR⟩ := exists_pos_eq_zero_of_notMem_Icc hχc hχp
  set Z := |a| + |b| with hZd
  have hab : ∀ z, z ∉ Set.Icc (-Z) Z → z ∉ Set.Icc a b := fun z hz hm =>
    hz ⟨by linarith [hm.1, neg_abs_le a, abs_nonneg b], by linarith [hm.2, le_abs_self b, abs_nonneg a]⟩
  set χ1 : ℝ → ℝ := fun r => χ r * (1 / (cr - orr)) with hχ1
  set χ2 : ℝ → ℝ := fun r => χ r * ((r - orr) / (cr - orr)) with hχ2
  have s1 : ContDiff ℝ ∞ χ1 := hχs.mul contDiff_const
  have s2 : ContDiff ℝ ∞ χ2 := hχs.mul ((contDiff_id.sub contDiff_const).div_const _)
  have c1 : HasCompactSupport χ1 := hχc.mul_right
  have c2 : HasCompactSupport χ2 := hχc.mul_right
  have p1 : ∀ r ∈ tsupport χ1, 0 < r := fun r hm => hχp r (tsupport_mul_subset_left hm)
  have p2 : ∀ r ∈ tsupport χ2, 0 < r := fun r hm => hχp r (tsupport_mul_subset_left hm)
  have z1 : ∀ r, r ∉ Set.Icc δ R → χ1 r = 0 := fun r hm => by simp [hχ1, hR r hm]
  have z2 : ∀ r, r ∉ Set.Icc δ R → χ2 r = 0 := fun r hm => by simp [hχ2, hR r hm]
  obtain ⟨B1, hB1⟩ := exists_abs_le_of_hasCompactSupport s1.continuous c1
  obtain ⟨B2, hB2⟩ := exists_abs_le_of_hasCompactSupport s2.continuous c2
  obtain ⟨Bt, hBt⟩ := tentFn_bound hac hcb
  have zs : ∀ z, z ∉ Set.Icc (-Z) Z → tentSlope a cz b z = 0 := fun z hz => (tent_out hac hcb (hab z hz)).1
  have zt : ∀ z, z ∉ Set.Icc (-Z) Z → tentFn a cz b z = 0 := fun z hz => (tent_out hac hcb (hab z hz)).2
  have hFr := h.2.1 δ R Z hδ
  have hFF := quad_F h δ R Z hδ
  have i1 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFF.1 s1.continuous.measurable
    (tentSlope_meas a cz b) hB1 (tentSlope_bound a cz b) z1 zs
  have i2 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFF.2 s1.continuous.measurable
    (tent_cont a cz b).measurable hB1 hBt z1 zt
  have i3 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFr.1 s2.continuous.measurable
    (tentSlope_meas a cz b) hB2 (tentSlope_bound a cz b) z2 zs
  have i4 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFr.2 s2.continuous.measurable
    (tent_cont a cz b).measurable hB2 hBt z2 zt
  have k1 := height_core (fun δ R Z hδ => (quad_F h δ R Z hδ).1) (fun δ R Z hδ => (quad_F h δ R Z hδ).2)
    (fun ψ a1 a2 a3 => (h.2.2 ψ a1 a2 a3).2.1) hac hcb s1 c1 p1
  have k2 := height_core (fun δ R Z hδ => (h.2.1 δ R Z hδ).1) (fun δ R Z hδ => (h.2.1 δ R Z hδ).2)
    (fun ψ a1 a2 a3 => (h.2.2 ψ a1 a2 a3).2.2.2) hac hcb s2 c2 p2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have e : (fun p : ℝ × ℝ => (χ p.1 : ℂ) * Φ p) = fun p =>
        (((χ1 p.1 * tentSlope a cz b p.2 : ℝ) : ℂ) * F p + ((χ1 p.1 * tentFn a cz b p.2 : ℝ) : ℂ) * Fz p) +
        (((χ2 p.1 * tentSlope a cz b p.2 : ℝ) : ℂ) * Fr p + ((χ2 p.1 * tentFn a cz b p.2 : ℝ) : ℂ) * Frz p) := by
      funext p; simp only [hΦ, hχ1, hχ2]; push_cast; ring
    have j1 : Integrable (fun p : ℝ × ℝ => ((χ1 p.1 * tentSlope a cz b p.2 : ℝ) : ℂ) * F p
        + ((χ1 p.1 * tentFn a cz b p.2 : ℝ) : ℂ) * Fz p) := i1.add i2
    have j2 : Integrable (fun p : ℝ × ℝ => ((χ2 p.1 * tentSlope a cz b p.2 : ℝ) : ℂ) * Fr p
        + ((χ2 p.1 * tentFn a cz b p.2 : ℝ) : ℂ) * Frz p) := i3.add i4
    rw [e, integral_add j1 j2, integral_add i1 i2, integral_add i3 i4, k1, k2]
    ring
  · intro p hp
    rcases not_and_or.1 (show ¬ (p.1 ∈ Set.Icc lo hi ∧ p.2 ∈ Set.Icc a b) from hp) with hh | hh
    · simp [image_eq_zero_of_notMem_tsupport (fun hm => hh (Set.Ioo_subset_Icc_self (hχt hm)))]
    · have ho := tent_out hac hcb hh
      simp [hΦ, ho.1, ho.2]

private theorem radial_pos {F Fr Fz Frz : ℝ × ℝ → ℂ} (h : IsMixedWeakQuad F Fr Fz Frz)
    {cr a b cz oz : ℝ} (ha : 0 < a) (hac : a < cr) (hcb : cr < b) :
    ∫ p in Set.Icc a b ×ˢ Set.Icc (min cz oz) (max cz oz),
      cornerTerm cr (if p.1 ≤ cr then a else b) cz oz F Fr Fz Frz p = 0 := by
  set lo := min cz oz
  set hi := max cz oz
  have hmeas : MeasurableSet (Set.Icc a b ×ˢ Set.Icc lo hi) := measurableSet_Icc.prod measurableSet_Icc
  set Φ : ℝ × ℝ → ℂ := fun p =>
    ((tentSlope a cr b p.1 : ℝ) : ℂ) * ((((1 / (cz - oz)) : ℝ) : ℂ) * F p + (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Fz p)
    + ((tentFn a cr b p.1 : ℝ) : ℂ) *
      ((((1 / (cz - oz)) : ℝ) : ℂ) * Fr p + (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Frz p) with hΦ
  have heq : Set.EqOn (fun p => cornerTerm cr (if p.1 ≤ cr then a else b) cz oz F Fr Fz Frz p) Φ
      (Set.Icc a b ×ˢ Set.Icc lo hi) := by
    intro p hp
    have hr := hp.1
    simp only [cornerTerm, hΦ]
    rw [tent_eq_on hac hcb hr]
    unfold tentSlope
    rw [ite_eq_left hr]
    ring
  by_cases hI : IntegrableOn (fun p => cornerTerm cr (if p.1 ≤ cr then a else b) cz oz F Fr Fz Frz p)
      (Set.Icc a b ×ˢ Set.Icc lo hi)
  swap
  · exact integral_undef hI
  rw [setIntegral_congr_fun hmeas heq]
  have hIp : Integrable Φ ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc lo hi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hI.congr_fun heq hmeas
  have hsw : ∫ p in Set.Icc a b ×ˢ Set.Icc lo hi, Φ p = ∫ q in Set.Icc lo hi ×ˢ Set.Icc a b, Φ q.swap := by
    rw [Measure.volume_eq_prod]; exact (setIntegral_prod_swap _ _ Φ).symm
  rw [hsw]
  have hIs : IntegrableOn (fun q : ℝ × ℝ => Φ q.swap) (Set.Icc lo hi ×ˢ Set.Icc a b) := by
    have := hIp.swap
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at this
    exact this
  refine setIntegral_Icc_prod_eq_zero_of_contDiff hIs ?_
  intro χ hχs hχc hχt
  obtain ⟨Z, hZ⟩ := exists_eq_zero_of_notMem_Icc_neg hχc
  set χ1 : ℝ → ℝ := fun z => (1 / (cz - oz)) * χ z with hχ1
  set χ2 : ℝ → ℝ := fun z => ((z - oz) / (cz - oz)) * χ z with hχ2
  have s1 : ContDiff ℝ ∞ χ1 := contDiff_const.mul hχs
  have s2 : ContDiff ℝ ∞ χ2 := ((contDiff_id.sub contDiff_const).div_const _).mul hχs
  have c1 : HasCompactSupport χ1 := hχc.mul_left
  have c2 : HasCompactSupport χ2 := hχc.mul_left
  have z1 : ∀ z, z ∉ Set.Icc (-Z) Z → χ1 z = 0 := fun z hm => by simp [hχ1, hZ z hm]
  have z2 : ∀ z, z ∉ Set.Icc (-Z) Z → χ2 z = 0 := fun z hm => by simp [hχ2, hZ z hm]
  obtain ⟨B1, hB1⟩ := exists_abs_le_of_hasCompactSupport s1.continuous c1
  obtain ⟨B2, hB2⟩ := exists_abs_le_of_hasCompactSupport s2.continuous c2
  obtain ⟨Bt, hBt⟩ := tentFn_bound hac hcb
  have zs : ∀ r, r ∉ Set.Icc a b → tentSlope a cr b r = 0 := fun r hm => (tent_out hac hcb hm).1
  have zt : ∀ r, r ∉ Set.Icc a b → tentFn a cr b r = 0 := fun r hm => (tent_out hac hcb hm).2
  have hFr := h.2.1 a b Z ha
  have hFF := quad_F h a b Z ha
  have i1 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFF.1 (tentSlope_meas a cr b)
    s1.continuous.measurable (tentSlope_bound a cr b) hB1 zs z1
  have i2 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFr.1 (tent_cont a cr b).measurable
    s1.continuous.measurable hBt hB1 zt z1
  have i3 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFF.2 (tentSlope_meas a cr b)
    s2.continuous.measurable (tentSlope_bound a cr b) hB2 zs z2
  have i4 := integrable_mul_mul_of_integrableOn_prod measurableSet_Icc measurableSet_Icc hFr.2 (tent_cont a cr b).measurable
    s2.continuous.measurable hBt hB2 zt z2
  have k1 := radial_core (fun δ R Z hδ => (quad_F h δ R Z hδ).1) (fun δ R Z hδ => (h.2.1 δ R Z hδ).1)
    (fun ψ a1 a2 a3 => (h.2.2 ψ a1 a2 a3).1) ha hac hcb s1 c1
  have k2 := radial_core (fun δ R Z hδ => (quad_F h δ R Z hδ).2) (fun δ R Z hδ => (h.2.1 δ R Z hδ).2)
    (fun ψ a1 a2 a3 => (h.2.2 ψ a1 a2 a3).2.2.1) ha hac hcb s2 c2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have e : ∫ q : ℝ × ℝ, (χ q.1 : ℂ) * Φ q.swap = ∫ p : ℝ × ℝ, (χ p.2 : ℂ) * Φ p := by
      rw [Measure.volume_eq_prod]; exact integral_prod_swap (fun p : ℝ × ℝ => (χ p.2 : ℂ) * Φ p)
    rw [e]
    have e2 : (fun p : ℝ × ℝ => (χ p.2 : ℂ) * Φ p) = fun p =>
        (((tentSlope a cr b p.1 * χ1 p.2 : ℝ) : ℂ) * F p + ((tentFn a cr b p.1 * χ1 p.2 : ℝ) : ℂ) * Fr p) +
        (((tentSlope a cr b p.1 * χ2 p.2 : ℝ) : ℂ) * Fz p + ((tentFn a cr b p.1 * χ2 p.2 : ℝ) : ℂ) * Frz p) := by
      funext p; simp only [hΦ, hχ1, hχ2]; push_cast; ring
    have j1 : Integrable (fun p : ℝ × ℝ => ((tentSlope a cr b p.1 * χ1 p.2 : ℝ) : ℂ) * F p
        + ((tentFn a cr b p.1 * χ1 p.2 : ℝ) : ℂ) * Fr p) := i1.add i2
    have j2 : Integrable (fun p : ℝ × ℝ => ((tentSlope a cr b p.1 * χ2 p.2 : ℝ) : ℂ) * Fz p
        + ((tentFn a cr b p.1 * χ2 p.2 : ℝ) : ℂ) * Frz p) := i3.add i4
    rw [e2, integral_add j1 j2, integral_add i1 i2, integral_add i3 i4, k1, k2]
    ring
  · intro q hq
    rcases not_and_or.1 (show ¬ (q.1 ∈ Set.Icc lo hi ∧ q.2 ∈ Set.Icc a b) from hq) with hh | hh
    · simp [image_eq_zero_of_notMem_tsupport (fun hm => hh (Set.Ioo_subset_Icc_self (hχt hm)))]
    · have ho := tent_out hac hcb hh
      simp [hΦ, ho.1, ho.2]

private lemma corner_aesm {F Fr Fz Frz : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} {cr cz oz : ℝ} {o : ℝ × ℝ → ℝ}
    (ho : Measurable o) (h1 : AEStronglyMeasurable F (volume.restrict S))
    (h2 : AEStronglyMeasurable Fr (volume.restrict S)) (h3 : AEStronglyMeasurable Fz (volume.restrict S))
    (h4 : AEStronglyMeasurable Frz (volume.restrict S)) :
    AEStronglyMeasurable (fun p => cornerTerm cr (o p) cz oz F Fr Fz Frz p) (volume.restrict S) := by
  have m1 : Measurable (fun p : ℝ × ℝ => (((1 / (cr - o p)) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_const.div (measurable_const.sub ho))
  have m2 : Measurable (fun p : ℝ × ℝ => ((((p.1 - o p) / (cr - o p)) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_fst.sub ho).div (measurable_const.sub ho))
  have m3 : Measurable (fun p : ℝ × ℝ => ((((p.2 - oz) / (cz - oz)) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_snd.sub measurable_const).div measurable_const)
  have m4 : Measurable (fun _ : ℝ × ℝ => (((1 / (cz - oz)) : ℝ) : ℂ)) := measurable_const
  unfold cornerTerm
  exact (((m1.aestronglyMeasurable.mul m4.aestronglyMeasurable).mul h1).add
    ((m1.aestronglyMeasurable.mul m3.aestronglyMeasurable).mul h3)).add
    ((m2.aestronglyMeasurable.mul m4.aestronglyMeasurable).mul h2) |>.add
    ((m2.aestronglyMeasurable.mul m3.aestronglyMeasurable).mul h4)

private theorem radial_zero {F Fr Fz Frz : ℝ × ℝ → ℂ} (h : IsMixedWeakQuad F Fr Fz Frz)
    {cr b cz oz : ℝ} (hcr : 0 < cr) (hcb : cr < b) :
    ∫ p in Set.Icc 0 b ×ˢ Set.Icc (min cz oz) (max cz oz),
      cornerTerm cr (if p.1 ≤ cr then 0 else b) cz oz F Fr Fz Frz p = 0 := by
  set T := Set.Icc (min cz oz) (max cz oz)
  set g : ℝ → ℝ × ℝ → ℂ := fun a p => cornerTerm cr (if p.1 ≤ cr then a else b) cz oz F Fr Fz Frz p with hg
  show ∫ p in Set.Icc 0 b ×ˢ T, g 0 p = 0
  set S0 := Set.Icc (0 : ℝ) b ×ˢ T
  have hS0 : MeasurableSet S0 := measurableSet_Icc.prod measurableSet_Icc
  by_cases hI : IntegrableOn (g 0) S0
  swap
  · exact integral_undef hI
  set an : ℕ → ℝ := fun n => cr / ((n : ℝ) + 2) with han
  have han_pos : ∀ n, 0 < an n := fun n => by simp only [han]; positivity
  have han_le : ∀ n, an n ≤ cr / 2 := fun n => by
    simp only [han]
    exact div_le_div_of_nonneg_left hcr.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have han_t : Tendsto an atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz : ∀ n, ∫ p in Set.Icc (an n) b ×ˢ T, g (an n) p = 0 := fun n =>
    radial_pos h (han_pos n) (by linarith [han_le n]) hcb
  set Z := |cz| + |oz|
  have hTZ : T ⊆ Set.Icc (-Z) Z := by
    intro z hm
    have h1 := hm.1
    have h2 := hm.2
    constructor
    · have : -Z ≤ min cz oz := le_min (by linarith [neg_abs_le cz, abs_nonneg oz])
        (by linarith [neg_abs_le oz, abs_nonneg cz])
      linarith
    · have : max cz oz ≤ Z := max_le (by linarith [le_abs_self cz, abs_nonneg oz])
        (by linarith [le_abs_self oz, abs_nonneg cz])
      linarith
  have hsub : S0 ⊆ Set.Icc 0 b ×ˢ Set.Icc (-Z) Z := Set.prod_mono le_rfl hTZ
  set W := |1 / (cz - oz)|
  set M := 2 / cr * (W + 1)
  have hM : 0 ≤ M := by positivity
  set bound : ℝ × ℝ → ℝ := S0.indicator (fun p => M * (‖F p‖ + ‖Fz p‖ + ‖(p.1 : ℂ) * Fr p‖
    + ‖(p.1 : ℂ) * Frz p‖) + ‖g 0 p‖)
  have hq := h.1 b Z
  have hbi : Integrable bound := by
    refine (integrable_indicator_iff hS0).2 ?_
    refine Integrable.add (Integrable.const_mul ?_ M) hI.norm
    exact (((hq.1.mono_set hsub).norm.add (hq.2.1.mono_set hsub).norm).add
      (hq.2.2.1.mono_set hsub).norm).add (hq.2.2.2.mono_set hsub).norm
  have hreg : ∀ n, MeasurableSet (Set.Icc (an n) b ×ˢ T) := fun n => measurableSet_Icc.prod measurableSet_Icc
  have hregsub : ∀ n, Set.Icc (an n) b ×ˢ T ⊆ Set.Icc (an n) b ×ˢ Set.Icc (-Z) Z := fun n =>
    Set.prod_mono le_rfl hTZ
  have L := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun n => (Set.Icc (an n) b ×ˢ T).indicator (g (an n))) (f := S0.indicator (g 0)) bound ?_ ?_ hbi ?_
  · have e1 : ∀ n, ∫ p, (Set.Icc (an n) b ×ˢ T).indicator (g (an n)) p = 0 := fun n => by
      rw [integral_indicator (hreg n)]; exact hz n
    simp only [e1] at L
    rw [integral_indicator hS0] at L
    exact tendsto_nhds_unique tendsto_const_nhds L |>.symm
  · refine Eventually.of_forall fun n => (aestronglyMeasurable_indicator_iff (hreg n)).2 ?_
    have hq1 := quad_F h (an n) b Z (han_pos n)
    have hq2 := h.2.1 (an n) b Z (han_pos n)
    exact corner_aesm (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
        measurable_const)
      (hq1.1.mono_set (hregsub n)).aestronglyMeasurable (hq2.1.mono_set (hregsub n)).aestronglyMeasurable
      (hq1.2.mono_set (hregsub n)).aestronglyMeasurable (hq2.2.mono_set (hregsub n)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun p => ?_
    have hbnn : 0 ≤ bound p := Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hp : p ∈ Set.Icc (an n) b ×ˢ T
    · have hp0 : p ∈ S0 := ⟨⟨(han_pos n).le.trans hp.1.1, hp.1.2⟩, hp.2⟩
      rw [Set.indicator_of_mem hp]
      simp only [bound]
      rw [Set.indicator_of_mem hp0]
      by_cases hc : p.1 ≤ cr
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        simp only [hg, ite_eq_left hc, cornerTerm]
        set a := an n
        have ha0 := han_pos n
        have hale := han_le n
        have hp1 : a ≤ p.1 := hp.1.1
        have hcra : cr / 2 ≤ cr - a := by linarith
        have hcra0 : 0 < cr - a := by linarith
        have b1 : |1 / (cr - a)| ≤ 2 / cr := by
          rw [abs_of_pos (by positivity), div_le_div_iff₀ hcra0 hcr]; linarith
        have b3 : |(p.1 - a) / (cr - a)| ≤ 2 / cr * |p.1| := by
          rw [abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.1 - a), abs_of_pos hcra0,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.1), div_le_iff₀ hcra0]
          have : 2 / cr * p.1 * (cr - a) ≥ 2 / cr * p.1 * (cr / 2) :=
            mul_le_mul_of_nonneg_left hcra (mul_nonneg (by positivity) (by linarith))
          have e : 2 / cr * p.1 * (cr / 2) = p.1 := by field_simp
          linarith
        have b2 : |(p.2 - oz) / (cz - oz)| ≤ 1 := by
          by_cases hzo : cz = oz
          · simp [hzo]
          · rw [abs_div, div_le_one (abs_pos.2 (sub_ne_zero.2 hzo))]
            have t1 := hp.2.1
            have t2 := hp.2.2
            rcases le_total cz oz with hh | hh
            · rw [min_eq_left hh] at t1; rw [max_eq_right hh] at t2
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            · rw [min_eq_right hh] at t1; rw [max_eq_left hh] at t2
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        have hW : W ≤ W + 1 := by linarith
        have hW0 : 0 ≤ W := abs_nonneg _
        have n1 : ‖(((1 / (cr - a) : ℝ)) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * F p‖ ≤ M * ‖F p‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul b1 hW (abs_nonneg _) (by positivity)) (norm_nonneg _)
        have n2 : ‖(((1 / (cr - a) : ℝ)) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Fz p‖ ≤ M * ‖Fz p‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul b1 (b2.trans (by linarith : (1 : ℝ) ≤ W + 1)) (abs_nonneg _) (by positivity))
            (norm_nonneg _)
        have n3 : ‖(((p.1 - a) / (cr - a) : ℝ) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * Fr p‖
            ≤ M * ‖(p.1 : ℂ) * Fr p‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_right (mul_le_mul b3 hW (abs_nonneg _) (by positivity)) (norm_nonneg (Fr p))
          calc _ ≤ 2 / cr * |p.1| * (W + 1) * ‖Fr p‖ := this
            _ = M * (|p.1| * ‖Fr p‖) := by ring
        have n4 : ‖(((p.1 - a) / (cr - a) : ℝ) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Frz p‖
            ≤ M * ‖(p.1 : ℂ) * Frz p‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_right (mul_le_mul b3 (b2.trans (by linarith : (1 : ℝ) ≤ W + 1)) (abs_nonneg _)
            (by positivity)) (norm_nonneg (Frz p))
          calc _ ≤ 2 / cr * |p.1| * (W + 1) * ‖Frz p‖ := this
            _ = M * (|p.1| * ‖Frz p‖) := by ring
        calc _ ≤ ‖(((1 / (cr - a) : ℝ)) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * F p‖
              + ‖(((1 / (cr - a) : ℝ)) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Fz p‖
              + ‖(((p.1 - a) / (cr - a) : ℝ) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * Fr p‖
              + ‖(((p.1 - a) / (cr - a) : ℝ) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Frz p‖ :=
              norm_add₄_le
          _ ≤ M * ‖F p‖ + M * ‖Fz p‖ + M * ‖(p.1 : ℂ) * Fr p‖ + M * ‖(p.1 : ℂ) * Frz p‖ := by linarith
          _ = _ := by ring
      · have e : g (an n) p = g 0 p := by simp only [hg, ite_eq_right hc]
        rw [e]
        have : 0 ≤ M * (‖F p‖ + ‖Fz p‖ + ‖(p.1 : ℂ) * Fr p‖ + ‖(p.1 : ℂ) * Frz p‖) := by positivity
        linarith
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact hbnn
  · filter_upwards [ae_fst_ne 0] with p hp0
    by_cases hS : p ∈ S0
    · have hpos : 0 < p.1 := lt_of_le_of_ne hS.1.1 (Ne.symm hp0)
      have hev : ∀ᶠ n in atTop, an n < p.1 := han_t.eventually (gt_mem_nhds hpos)
      rw [Set.indicator_of_mem hS]
      by_cases hc : p.1 ≤ cr
      · have c1 : ContinuousAt (fun o : ℝ => (((1 / (cr - o)) : ℝ) : ℂ)) 0 :=
          Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp; linarith))
        have c2 : ContinuousAt (fun o : ℝ => ((((p.1 - o) / (cr - o)) : ℝ) : ℂ)) 0 :=
          Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
              (by simp; linarith))
        have cΨ : ContinuousAt (fun o => cornerTerm cr o cz oz F Fr Fz Frz p) 0 := by
          unfold cornerTerm
          exact ((((c1.mul continuousAt_const).mul continuousAt_const).add
            ((c1.mul continuousAt_const).mul continuousAt_const)).add
            ((c2.mul continuousAt_const).mul continuousAt_const)).add
            ((c2.mul continuousAt_const).mul continuousAt_const)
        have t := cΨ.tendsto.comp han_t
        have e0 : g 0 p = cornerTerm cr 0 cz oz F Fr Fz Frz p := by simp only [hg, ite_eq_left hc]
        rw [e0]
        refine t.congr' ?_
        filter_upwards [hev] with n hn
        have hm : p ∈ Set.Icc (an n) b ×ˢ T := ⟨⟨hn.le, hS.1.2⟩, hS.2⟩
        rw [Set.indicator_of_mem hm]
        simp only [Function.comp, hg, ite_eq_left hc]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have hm : p ∈ Set.Icc (an n) b ×ˢ T := ⟨⟨hn.le, hS.1.2⟩, hS.2⟩
        rw [Set.indicator_of_mem hm]
        simp only [hg, ite_eq_right hc]
    · rw [Set.indicator_of_notMem hS]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have : p ∉ Set.Icc (an n) b ×ˢ T := fun hm =>
        hS ⟨⟨(han_pos n).le.trans hm.1.1, hm.1.2⟩, hm.2⟩
      exact (Set.indicator_of_notMem this _).symm

theorem radial_tent_zero {F Fr Fz Frz : ℝ × ℝ → ℂ} (h : IsMixedWeakQuad F Fr Fz Frz)
    {cr a b cz oz : ℝ} (ha : 0 ≤ a) (hac : a < cr) (hcb : cr < b) (_hz : oz ≠ cz) :
    ∫ p in Set.Icc a b ×ˢ Set.Icc (min cz oz) (max cz oz),
      cornerTerm cr (if p.1 ≤ cr then a else b) cz oz F Fr Fz Frz p = 0 := by
  rcases ha.lt_or_eq with ha' | ha'
  · exact radial_pos h ha' hac hcb
  · subst ha'
    exact radial_zero h hac hcb

end Breakdown.CellCert.CellFormula
