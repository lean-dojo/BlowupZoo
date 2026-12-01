/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.VelocityPrimitive

/-!
# Jump-logarithm displacement on a half cell

The checked global square integral controls every half-cell primitive by
Cauchy--Schwarz. No pointwise bound at a spline knot is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

private theorem abs_integral_jump_le_of_le {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 10) (hab : a ≤ b) (hlen : b - a ≤ 1 / 1600) :
    |∫ y in a..b, candidateThirdBoundaryError y| ≤ 1 / 10 ^ 8 := by
  have he : MemLp candidateThirdBoundaryError 2 (volume.restrict (Ioc a b)) :=
    memLp_candidateThirdBoundaryError.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
  have hone : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc a b)) :=
    memLp_const 1
  have hcs := integral_abs_mul_le_sqrt_integral_sq hone he
  simp only [one_mul, one_pow] at hcs
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hcs
  have habs := (intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := candidateThirdBoundaryError) hab).trans hcs
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs
  rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun y _ ↦ sq_nonneg _)] at hs
  have hi : IntervalIntegrable (fun y ↦ candidateThirdBoundaryError y ^ 2)
      volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      memLp_candidateThirdBoundaryError.integrable_sq
  have hemax := (intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun y ↦ sq_nonneg (candidateThirdBoundaryError y))
    hi).trans integral_candidateThirdBoundaryError_sq_le
  have hprod := mul_le_mul_of_nonneg_left hemax (sub_nonneg.mpr hab)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)).1
  rw [sq_abs]
  nlinarith

/-- Jump logarithms cause at most `10⁻⁸` curvature displacement on a half cell. -/
theorem abs_integral_candidateThirdBoundaryError_div_pi_le {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 5) (hb : b ∈ Icc (0 : ℝ) 5)
    (hlen : |b - a| ≤ 1 / 1600) :
    |∫ y in a..b, candidateThirdBoundaryError y / Real.pi| ≤ 1 / 10 ^ 8 := by
  have hraw : |∫ y in a..b, candidateThirdBoundaryError y| ≤ 1 / 10 ^ 8 := by
    rcases le_total a b with hab | hba
    · exact abs_integral_jump_le_of_le ha.1 (by linarith [hb.2]) hab
        (by rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hlen)
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact abs_integral_jump_le_of_le hb.1 (by linarith [ha.2]) hba
        (by rwa [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] at hlen)
  rw [intervalIntegral.integral_div, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).2
  nlinarith [Real.pi_gt_three]

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
