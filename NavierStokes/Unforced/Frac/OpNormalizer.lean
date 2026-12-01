/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StOperator

/-!
# The normalizing constant of `(-Δ)^α` is a convergent positive integral

## Motivation

The operator `fractionalPowerAt α` divides by the constant
`c_α = ∫ |z|^{-(3+2α)} (cos z₁ - 1 + z₁²/2) dz`. The symbol of the operator is `(2π|ξ|)^{2α}`
only if this integral converges and is not zero. This module proves both. It serves the
symbol of the operator, in the analogue with fractional dissipation (question `unforced`).
The cell layer of the unforced equations also reaches it.

## The idea

The function `cos t - 1 + t²/2` is nonnegative, at most `t⁴` for `|t| ≤ 1` and at most `t²`
for all `t`. With `|z₁| ≤ |z|` the integrand is at most `|z|^{1-2α}` for `|z| < 1` and at most
`|z|^{-1-2α}` for `|z| ≥ 1`. This radial majorant (`radialBound`) is integrable on `ℝ³` when
`1 < α < 2`. The integrand is strictly positive on the open half space `z₁ > 0`, which has
positive measure, so the integral is positive.

## Main results

* **all** `Breakdown.normalizer`: `NormalizerStatement`: for `1 < α < 2` the integrand of
  `fractionalNormalizer α` is integrable and `0 < fractionalNormalizer α`.
* **general lemma** `Breakdown.FracInternal.radialBound_integrable`: for `1 < α < 2` the function
  `z ↦ radialBound α ‖z‖` is integrable on `ℝ³`, where `radialBound α y` is `y^{1-2α}` for
  `y < 1` and `y^{-1-2α}` otherwise.
* **general lemma** `Breakdown.FracInternal.integrand_nonneg`,
  `Breakdown.FracInternal.integrand_le`, `Breakdown.FracInternal.integrand_integrable`: the
  integrand is nonnegative, is at most the radial majorant when `1 < α`, and is integrable when
  `1 < α < 2`.

The other 2 public declarations are the definition of `radialBound` and the continuity of the
first coordinate.

## Relations

`Breakdown.NormalizerStatement` is defined in `NavierStokes.Unforced.Frac.StOperator`. The
theorem is used by `NavierStokes.Unforced.Frac.OpExports`,
`NavierStokes.Unforced.Frac.RegPowerPhysPower`, `NavierStokes.Unforced.Frac.SpaceLowerBound`
and the two export modules, and it is the hypothesis of `Breakdown.symbolScalar`.

## What stays open

Nothing: the statement is proved for all `1 < α < 2`.
-/

@[expose] public section

open MeasureTheory Real Set

noncomputable section

namespace Breakdown

namespace FracInternal

def radialBound (α : ℝ) (y : ℝ) : ℝ :=
  if y < 1 then y ^ (1 - 2 * α) else y ^ (-1 - 2 * α)

theorem radialBound_integrable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Integrable (fun z : Space => radialBound α ‖z‖) := by
  refine (integrable_fun_norm_addHaar (volume : Measure Space) (f := radialBound α)).mpr ?_
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ => y ^ (3 - 2 * α)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [radialBound, ite_eq_left hy.2]
    rw [show (3 - 2 * α) = ((2 : ℕ) : ℝ) + (1 - 2 * α) by push_cast; ring, rpow_add hy.1,
      rpow_natCast]
  · have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * α)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy1 : (1 : ℝ) < y := hy
    simp only [radialBound, ite_eq_right (not_lt.mpr hy1.le)]
    rw [show (1 - 2 * α) = ((2 : ℕ) : ℝ) + (-1 - 2 * α) by push_cast; ring,
      rpow_add (by linarith), rpow_natCast]

theorem coord_continuous : Continuous fun z : Space => z 0 := by
  fun_prop

theorem integrand_nonneg (α : ℝ) (z : Space) :
    0 ≤ ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2) :=
  mul_nonneg (rpow_nonneg (norm_nonneg _) _)
    (by linarith [one_sub_sq_div_two_le_cos (x := z 0)])

theorem integrand_le {α : ℝ} (hα1 : 1 < α) (z : Space) :
    ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2) ≤ radialBound α ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · have e2 : (0 : ℝ) ^ (1 - 2 * α) = 0 := zero_rpow (by linarith)
    simp [radialBound, e2]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have ht : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hp : 0 < ‖z‖ ^ (-(3 + 2 * α)) := rpow_pos_of_pos hr _
    by_cases h1 : ‖z‖ < 1
    · simp only [radialBound, ite_eq_left h1]
      have hb := (abs_le.mp (cos_bound (x := z 0) (by linarith))).2
      have h4a : |z 0| ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ht 4
      have h4 : Real.cos (z 0) - 1 + (z 0) ^ 2 / 2 ≤ ‖z‖ ^ 4 := by
        nlinarith [pow_nonneg (abs_nonneg (z 0)) 4]
      calc _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * ‖z‖ ^ 4 := mul_le_mul_of_nonneg_left h4 hp.le
        _ = ‖z‖ ^ (1 - 2 * α) := by
          rw [← rpow_natCast, ← rpow_add hr]
          congr 1
          push_cast
          ring
    · simp only [radialBound, ite_eq_right h1]
      have h2a : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at h2a
      have h2 : Real.cos (z 0) - 1 + (z 0) ^ 2 / 2 ≤ ‖z‖ ^ 2 := by
        nlinarith [cos_le_one (z 0)]
      calc _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hp.le
        _ = ‖z‖ ^ (-1 - 2 * α) := by
          rw [← rpow_natCast, ← rpow_add hr]
          congr 1
          push_cast
          ring

theorem integrand_integrable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2)) volume := by
    apply Measurable.aestronglyMeasurable
    have hc : Continuous fun z : Space => Real.cos (z 0) - 1 + (z 0) ^ 2 / 2 := by
      have := coord_continuous
      fun_prop
    exact (measurable_norm.pow_const _).mul hc.measurable
  refine (radialBound_integrable hα1 hα2).mono' hmeas (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg α z)]
  exact integrand_le hα1 z

end FracInternal

open FracInternal in
theorem normalizer : NormalizerStatement := by
  intro α hα1 hα2
  have hint := integrand_integrable hα1 hα2
  refine ⟨hint, ?_⟩
  unfold fractionalNormalizer
  rw [integral_pos_iff_support_of_nonneg (fun z => integrand_nonneg α z) hint]
  have hopen : IsOpen {z : Space | 0 < z 0} := isOpen_lt continuous_const coord_continuous
  have hne : ({z : Space | 0 < z 0}).Nonempty := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono ?_)
  intro z hz
  have hz0 : z 0 ≠ 0 := ne_of_gt hz
  have hzne : z ≠ 0 := fun h => hz0 (by simp [h])
  have hlt := one_sub_sq_div_two_lt_cos hz0
  exact (mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hzne) _) (by linarith)).ne'

end Breakdown
