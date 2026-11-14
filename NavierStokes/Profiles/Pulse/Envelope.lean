/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Pulse.Growth
public import CAS.IntegrationTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Gaussian bounds from a decreasing instantaneous rate

The pulse of Proposition 7.2 grows and then decays in the pulse coordinate `v ∈ [0, L_s]`, and its
envelope `P(v)` obeys the Gaussian bounds (7.16),
`exp(-C (v - L_s/2)^2 / L_s) ≤ P(v) ≤ exp(-c (v - L_s/2)^2 / L_s)`. Such bounds follow from an
instantaneous rate that vanishes at the midpoint and has derivative between two negative multiples
of `1 / L_s`. The integral is oriented, so a point before the midpoint reverses the integration
limits, and the same quadratic bounds hold on both sides. For the scalar reference rate the
constants are uniform in the slot length.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.2, Step 1: the Gaussian bounds (7.16) of the envelope.
-/

public section

namespace NavierStokes.GaussianEnvelope

open Set MeasureTheory

/-- Envelope normalized to one at the midpoint. -/
@[expose] noncomputable def envelope (rate : ℝ → ℝ) (midpoint time : ℝ) : ℝ :=
  Real.exp (∫ x in midpoint..time, rate x)

/-- Exact integral of a centered affine rate, for either order of the endpoints. -/
private theorem integral_centered_linear (k midpoint a b : ℝ) :
    (∫ x in a..b, k * (x - midpoint)) =
      k * ((b - midpoint) ^ 2 - (a - midpoint) ^ 2) / 2 := by
  cas

/-- Local derivative bounds on the rate integrate to a quadratic sandwich around
its zero at the midpoint. -/
private theorem integral_quadratic_bounds {D : Set ℝ} {rate : ℝ → ℝ}
    {midpoint time lower upper : ℝ} (hD : Convex ℝ D)
    (hcont : ContinuousOn rate D)
    (hdiff : DifferentiableOn ℝ rate (interior D))
    (hderiv : ∀ x ∈ interior D, lower ≤ deriv rate x ∧ deriv rate x ≤ upper)
    (hm : midpoint ∈ D) (ht : time ∈ D) (hzero : rate midpoint = 0) :
    lower * (time - midpoint) ^ 2 / 2 ≤ (∫ x in midpoint..time, rate x) ∧
      (∫ x in midpoint..time, rate x) ≤ upper * (time - midpoint) ^ 2 / 2 := by
  have hlo := hD.mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun x hx ↦ (hderiv x hx).1)
  have hhi := hD.image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun x hx ↦ (hderiv x hx).2)
  have hlin (k : ℝ) : Continuous (fun x : ℝ ↦ k * (x - midpoint)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  rcases le_total midpoint time with hmt | htm
  · have hsub : Icc midpoint time ⊆ D := hD.ordConnected.out hm ht
    have hint : IntervalIntegrable rate volume midpoint time :=
      (hcont.mono hsub).intervalIntegrable_of_Icc hmt
    have hl : (∫ x in midpoint..time, lower * (x - midpoint)) ≤
        ∫ x in midpoint..time, rate x := by
      apply intervalIntegral.integral_mono_on hmt
        ((hlin lower).intervalIntegrable midpoint time) hint
      intro x hx
      simpa only [hzero, sub_zero] using hlo midpoint hm x (hsub hx) hx.1
    have hu : (∫ x in midpoint..time, rate x) ≤
        ∫ x in midpoint..time, upper * (x - midpoint) := by
      apply intervalIntegral.integral_mono_on hmt hint
        ((hlin upper).intervalIntegrable midpoint time)
      intro x hx
      simpa only [hzero, sub_zero] using hhi midpoint hm x (hsub hx) hx.1
    rw [integral_centered_linear] at hl hu
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] using And.intro hl hu
  · have hsub : Icc time midpoint ⊆ D := hD.ordConnected.out ht hm
    have hint : IntervalIntegrable rate volume time midpoint :=
      (hcont.mono hsub).intervalIntegrable_of_Icc htm
    have hl : (∫ x in time..midpoint, upper * (x - midpoint)) ≤
        ∫ x in time..midpoint, rate x := by
      apply intervalIntegral.integral_mono_on htm
        ((hlin upper).intervalIntegrable time midpoint) hint
      intro x hx
      have h := hhi x (hsub hx) midpoint hm hx.2
      rw [hzero] at h
      nlinarith
    have hu : (∫ x in time..midpoint, rate x) ≤
        ∫ x in time..midpoint, lower * (x - midpoint) := by
      apply intervalIntegral.integral_mono_on htm hint
        ((hlin lower).intervalIntegrable time midpoint)
      intro x hx
      have h := hlo x (hsub hx) midpoint hm hx.2
      rw [hzero] at h
      nlinarith
    rw [integral_centered_linear] at hl hu
    rw [intervalIntegral.integral_symm time midpoint]
    constructor <;> nlinarith

/-- Gaussian upper and lower bounds with the paper's slot-length normalization. -/
private theorem gaussian_envelope_bounds {D : Set ℝ} {rate : ℝ → ℝ}
    {midpoint time c C ell : ℝ} (hD : Convex ℝ D)
    (hcont : ContinuousOn rate D)
    (hdiff : DifferentiableOn ℝ rate (interior D))
    (hderiv : ∀ x ∈ interior D,
      -C / ell ≤ deriv rate x ∧ deriv rate x ≤ -c / ell)
    (hm : midpoint ∈ D) (ht : time ∈ D) (hzero : rate midpoint = 0) :
    Real.exp (-C * (time - midpoint) ^ 2 / (2 * ell)) ≤ envelope rate midpoint time ∧
      envelope rate midpoint time ≤ Real.exp (-c * (time - midpoint) ^ 2 / (2 * ell)) := by
  obtain ⟨hl, hu⟩ := integral_quadratic_bounds hD hcont hdiff hderiv hm ht hzero
  constructor
  · apply Real.exp_le_exp.2
    convert! hl using 1
    ring
  · apply Real.exp_le_exp.2
    convert! hu using 1
    ring

/-- The envelope is positive. -/
theorem envelope_pos (rate : ℝ → ℝ) (midpoint time : ℝ) :
    0 < envelope rate midpoint time := Real.exp_pos _

/-- Derivative of the paper's scalar reference rate in its magnitude variable. -/
noncomputable def referenceSlope (lam u s : ℝ) : ℝ :=
  -lam * s / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) -
    2 * lam * s / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- `referenceSlope` is the derivative of the net growth rate, including at zero. -/
private theorem hasDerivAt_netGrowth (lam u s : ℝ) :
    HasDerivAt (PulseGrowth.netGrowth lam u) (referenceSlope lam u s) s := by
  unfold PulseGrowth.netGrowth referenceSlope
  cas

/-- A positive lower bound on the magnitude of the rate derivative in the slot. -/
noncomputable def referenceMinSlope (lam u : ℝ) : ℝ :=
  lam * u / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- An upper bound on the magnitude of the rate derivative in the slot. -/
noncomputable def referenceMaxSlope (lam u : ℝ) : ℝ :=
  3 * lam * u / 2 + 3 * lam * u / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- The minimal reference slope is positive. -/
theorem referenceMinSlope_pos {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u) :
    0 < referenceMinSlope lam u := by cas

/-- Explicit, slot-length-independent bounds on the reference derivative. -/
private theorem referenceSlope_bounds {lam u s : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hs : s ∈ Icc (u / 2) (3 * u / 2)) :
    -referenceMaxSlope lam u ≤ referenceSlope lam u s ∧
      referenceSlope lam u s ≤ -referenceMinSlope lam u := by
  have hspos : 0 < s := by linarith [hs.1]
  have hn : 0 ≤ lam * s := le_of_lt (mul_pos hlam hspos)
  have hS : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hroot : 1 ≤ Real.sqrt (1 + s ^ 2) := Real.one_le_sqrt.2 hS
  have hden : 1 ≤ (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) := by nlinarith
  have hfirst : lam * s / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) ≤ lam * s := by
    apply (div_le_iff₀ (PulseGrowth.dampingDenominator_pos s)).2
    nlinarith [mul_le_mul_of_nonneg_left hden hn]
  have hfirst0 : 0 ≤ lam * s / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) :=
    div_nonneg hn (le_of_lt (PulseGrowth.dampingDenominator_pos s))
  have hfirstUpper : lam * s ≤ 3 * lam * u / 2 := by nlinarith [hs.2]
  have hsecondUpper : 2 * lam * s / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) ≤
      3 * lam * u / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by
    apply (div_le_div_iff_of_pos_right (PulseGrowth.dampingDenominator_pos u)).2
    nlinarith [hs.2]
  have hsecondLower : lam * u / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) ≤
      2 * lam * s / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by
    apply (div_le_div_iff_of_pos_right (PulseGrowth.dampingDenominator_pos u)).2
    nlinarith [hs.1]
  unfold referenceSlope referenceMaxSlope referenceMinSlope
  rw [neg_mul, neg_div]
  constructor <;> linarith

/-- The reference rate expressed in slot time. -/
noncomputable def referenceRate (lam u ell time : ℝ) : ℝ :=
  PulseGrowth.netGrowth lam u (PulseGrowth.slotMagnitude u ell time)

/-- Derivative of the reference rate in slot time, by the chain rule. -/
theorem hasDerivAt_referenceRate (lam u ell time : ℝ) :
    HasDerivAt (referenceRate lam u ell)
      (referenceSlope lam u (PulseGrowth.slotMagnitude u ell time) * (u / ell)) time := by
  have hs : HasDerivAt (PulseGrowth.slotMagnitude u ell) (u / ell) time := by
    change HasDerivAt (fun x : ℝ ↦ u / 2 + u * x / ell) (u / ell) time
    convert! (((hasDerivAt_id time).const_mul u).div_const ell).const_add (u / 2) using 1
    simp
  exact (hasDerivAt_netGrowth lam u (PulseGrowth.slotMagnitude u ell time)).comp time hs

/-- On the slot, the magnitude variable stays in `[u/2, 3u/2]`. -/
theorem slotMagnitude_mem_interval {u ell time : ℝ} (hu : 0 ≤ u) (ht : time ∈ Icc 0 ell) :
    PulseGrowth.slotMagnitude u ell time ∈ Icc (u / 2) (3 * u / 2) := by
  have hell : 0 ≤ ell := ht.1.trans ht.2
  have hq0 : 0 ≤ u * time / ell := div_nonneg (mul_nonneg hu ht.1) hell
  have hq1 : u * time / ell ≤ u := by
    rcases hell.eq_or_lt with h | h
    · simpa only [← h, div_zero] using hu
    · exact (div_le_iff₀ h).2 (mul_le_mul_of_nonneg_left ht.2 hu)
  unfold PulseGrowth.slotMagnitude
  constructor <;> linarith

/-- Bounds on the derivative in slot time, including zero and negative magnitudes. -/
private theorem referenceRate_deriv_bounds {lam u ell time : ℝ}
    (hlam : 0 < lam) (ht : time ∈ Icc 0 ell) :
    -(u * referenceMaxSlope lam u) / ell ≤ deriv (referenceRate lam u ell) time ∧
      deriv (referenceRate lam u ell) time ≤ -(u * referenceMinSlope lam u) / ell := by
  have positive_case {v : ℝ} (hv : 0 < v) :
      -(v * referenceMaxSlope lam v) / ell ≤
          referenceSlope lam v (PulseGrowth.slotMagnitude v ell time) * (v / ell) ∧
        referenceSlope lam v (PulseGrowth.slotMagnitude v ell time) * (v / ell) ≤
          -(v * referenceMinSlope lam v) / ell := by
    have hb := referenceSlope_bounds hlam hv (slotMagnitude_mem_interval hv.le ht)
    have hpos : 0 ≤ v / ell := div_nonneg hv.le (ht.1.trans ht.2)
    constructor
    · convert! mul_le_mul_of_nonneg_right hb.1 hpos using 1
      ring
    · convert! mul_le_mul_of_nonneg_right hb.2 hpos using 1
      ring
  rw [(hasDerivAt_referenceRate lam u ell time).deriv]
  rcases lt_trichotomy 0 u with hu | hu | hu
  · exact positive_case hu
  · subst u
    simp [referenceMinSlope, referenceMaxSlope]
  · have hb := positive_case (neg_pos.mpr hu)
    have hslot : PulseGrowth.slotMagnitude (-u) ell time =
        -PulseGrowth.slotMagnitude u ell time := by
      unfold PulseGrowth.slotMagnitude
      ring
    -- Reflecting the magnitude changes both factors' signs, preserving the curvature bounds.
    have hmax : (-u) * referenceMaxSlope lam (-u) = u * referenceMaxSlope lam u := by
      simp only [referenceMaxSlope, neg_sq]
      ring
    have hmin : (-u) * referenceMinSlope lam (-u) = u * referenceMinSlope lam u := by
      simp only [referenceMinSlope, neg_sq]
      ring
    have hslope : referenceSlope lam (-u) (PulseGrowth.slotMagnitude (-u) ell time) *
        (-u / ell) = referenceSlope lam u (PulseGrowth.slotMagnitude u ell time) * (u / ell) := by
      simp only [hslot, referenceSlope, neg_sq]
      ring
    simpa only [hmax, hmin, hslope] using hb

/-- Two-sided Gaussian bounds for the scalar reference envelope.

All analytic hypotheses of `gaussian_envelope_bounds` are proved here from the
explicit reference formula.  The constants depend on `lam` and `u`, not `ell`.
-/
theorem reference_gaussian_bounds {lam u ell time : ℝ}
    (hlam : 0 < lam) (hell : 0 < ell) (ht : time ∈ Icc 0 ell) :
    Real.exp (-(u * referenceMaxSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) ≤
        envelope (referenceRate lam u ell) (ell / 2) time ∧
      envelope (referenceRate lam u ell) (ell / 2) time ≤
        Real.exp (-(u * referenceMinSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) := by
  have hdiff : Differentiable ℝ (referenceRate lam u ell) :=
    fun x ↦ (hasDerivAt_referenceRate lam u ell x).differentiableAt
  apply gaussian_envelope_bounds (convex_Icc (0 : ℝ) ell)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  · intro x hx
    exact referenceRate_deriv_bounds hlam (interior_subset hx)
  · constructor <;> linarith
  · exact ht
  · exact PulseGrowth.netGrowth_slot_midpoint lam u ell (ne_of_gt hell)

end NavierStokes.GaussianEnvelope
