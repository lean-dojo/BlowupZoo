/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.OriginJet
public import PDE.Analysis.MeasureTheory.Lp.Continuous
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Weighted primitive bounds for the knot logarithms

Cauchy--Schwarz turns the certified global jump-logarithm energy into a
quantitative origin primitive bound. The resulting inverse-square-root
majorant is integrable at zero, even though a uniform derivative bound there
would be false for the rounded candidate.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Restriction of the jump-logarithm L² domain to any origin subinterval. -/
theorem memLp_candidateThirdBoundaryError_origin {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) :
    MemLp candidateThirdBoundaryError 2 (volume.restrict (Ioc (0 : ℝ) x)) :=
  memLp_candidateThirdBoundaryError.mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl)

/-- Every origin subinterval inherits the certified total jump energy. -/
private theorem integral_candidateThirdBoundaryError_sq_origin_le {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) :
    (∫ y in (0 : ℝ)..x, candidateThirdBoundaryError y ^ 2) ≤ 1 / 10 ^ 13 := by
  have hi : IntervalIntegrable (fun y ↦ candidateThirdBoundaryError y ^ 2)
      volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      memLp_candidateThirdBoundaryError.integrable_sq
  exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Filter.Eventually.of_forall fun y ↦ sq_nonneg _) hi).trans
      integral_candidateThirdBoundaryError_sq_le

/-- The weighted logarithmic primitive has square at most `x⁵/(5·10¹³)`. -/
theorem integral_candidateThirdBoundaryError_moment_sq_le {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) :
    (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) ^ 2 ≤
      x ^ 5 / (5 * 10 ^ 13) := by
  have hx0 := hx.1
  have hp : MemLp (fun y : ℝ ↦ y ^ 2) 2 (volume.restrict (Ioc (0 : ℝ) x)) :=
    (continuous_id.pow 2).continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have he := memLp_candidateThirdBoundaryError_origin hx
  have hcs := integral_abs_mul_le_sqrt_integral_sq hp he
  have hi : (∫ y in (0 : ℝ)..x, (y ^ 2) ^ 2) = x ^ 5 / 5 := by cas
  rw [← intervalIntegral.integral_of_le hx.1,
    ← intervalIntegral.integral_of_le hx.1,
    ← intervalIntegral.integral_of_le hx.1, hi] at hcs
  have hab := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun y ↦ y ^ 2 * candidateThirdBoundaryError y) hx.1
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hab.trans hcs)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hx.1 fun y _ ↦ sq_nonneg _)] at hs
  have h := mul_le_mul_of_nonneg_left (integral_candidateThirdBoundaryError_sq_origin_le hx)
    (by positivity : 0 ≤ x ^ 5 / 5)
  exact hs.trans (by convert h using 1; ring)

/-- The normalized jump primitive has only an integrable inverse-square-root majorant. -/
theorem abs_candidateThirdBoundaryError_moment_div_le {x : ℝ}
    (hx : 0 < x) (hx10 : x ≤ 10) :
    |(∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) /
      (Real.pi * x ^ 3)| ≤ 1 / (10 ^ 7 * Real.sqrt x) := by
  have h := integral_candidateThirdBoundaryError_moment_sq_le ⟨hx.le, hx10⟩
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hp : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (pow_pos hx 3))]
  apply (div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hx 3))).2
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs]
  calc
    _ ≤ x ^ 5 / (5 * 10 ^ 13) := h
    _ ≤ (1 / (10 ^ 7 * Real.sqrt x) * (Real.pi * x ^ 3)) ^ 2 := by
      have hid : (1 / (10 ^ 7 * Real.sqrt x) * (Real.pi * x ^ 3)) ^ 2 =
          Real.pi ^ 2 * x ^ 5 / 10 ^ 14 := by
        cas using hx.ne' hs.ne' hsq
      rw [hid]
      have hπ : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ x ^ 5)]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
