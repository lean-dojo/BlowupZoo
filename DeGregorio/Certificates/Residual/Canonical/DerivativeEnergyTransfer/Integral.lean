/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer.Density

/-!
# Integrated derivative error

The Hilbert isometry bounds both velocity curvature terms globally. Integrating
the remaining constant over the ten-unit support gives a small square error,
including at the origin. Multiplication by `x² ≤ 100` then supplies the ordinary
derivative error needed for the unweighted quadrature estimate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles Approximation

namespace DeGregorio.Certificates.Residual.DerivativeEnergyTransfer

local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes

/-- Every term of the square majorant is integrable on the profile support. -/
private theorem integrableOn_squareMajorant :
    IntegrableOn squareMajorant (Ioo (0 : ℝ) 10) := by
  have hA := (integrable_velocitySecondDerivativeError_sq.integrableOn
    (s := Ioo (0 : ℝ) 10)).const_mul 27
  have hB := (memLp_candidate_velocity_second.integrable_sq.integrableOn
    (s := Ioo (0 : ℝ) 10)).const_mul
    (12 * GlobalReplay.slopeError ^ 2)
  have hC : IntegrableOn (fun _ : ℝ ↦ 3000000000000 * GlobalReplay.slopeError ^ 2)
      (Ioo (0 : ℝ) 10) := integrableOn_const (by simp [Real.volume_Ioo])
  exact (hA.add hB).add hC

/-- Exact rational arithmetic closes the normalized derivative-transfer budget. -/
private theorem integral_squareMajorant_le :
    (∫ x in Ioo (0 : ℝ) 10, squareMajorant x) ≤ 1 / 10 ^ 18 := by
  have hA := (integrable_velocitySecondDerivativeError_sq.integrableOn
    (s := Ioo (0 : ℝ) 10)).const_mul 27
  have hB := (memLp_candidate_velocity_second.integrable_sq.integrableOn
    (s := Ioo (0 : ℝ) 10)).const_mul
    (12 * GlobalReplay.slopeError ^ 2)
  have hC : IntegrableOn (fun _ : ℝ ↦ 3000000000000 * GlobalReplay.slopeError ^ 2)
      (Ioo (0 : ℝ) 10) := integrableOn_const (by simp [Real.volume_Ioo])
  have hAB := hA.add hB
  change Integrable (fun x : ℝ ↦ (_ : ℝ) + _) _ at hAB
  have hAE : (∫ x in Ioo (0 : ℝ) 10, velocitySecondDerivativeError x ^ 2) ≤
      320 * GlobalReplay.slopeError ^ 2 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      integrable_velocitySecondDerivativeError_sq).trans
        integral_velocitySecondDerivativeError_sq_le
  have hBE : (∫ x in Ioo (0 : ℝ) 10, deriv (deriv uc) x ^ 2) ≤ 320 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      memLp_candidate_velocity_second.integrable_sq).trans
        integral_candidate_velocity_second_sq_le
  unfold squareMajorant
  rw [integral_add hAB hC, integral_add hA hB]
  simp only [integral_const_mul, setIntegral_const, smul_eq_mul]
  simp only [Real.volume_real_Ioo, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 10)]
  calc
    _ ≤ 27 * (320 * GlobalReplay.slopeError ^ 2) + 12 * GlobalReplay.slopeError ^ 2 * 320 +
        10 * (3000000000000 * GlobalReplay.slopeError ^ 2) := by
      have hBmul := mul_le_mul_of_nonneg_left hBE
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg GlobalReplay.slopeError))
      nlinarith only [hAE, hBmul]
    _ ≤ 1 / 10 ^ 18 := by norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]

/-- The origin-normalized derivative error is square integrable on `(0, 10)`. -/
theorem integrableOn_normalizedError_sq :
    IntegrableOn (fun x ↦ normalizedError x ^ 2) (Ioo (0 : ℝ) 10) := by
  apply integrableOn_squareMajorant.mono'
  · exact (measurable_normalizedError.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_normalizedError_sq_le] with x hx
    simpa only [Real.norm_eq_abs, abs_sq] using hx

/-- The whole support contributes at most `10⁻¹⁸` to the normalized error square. -/
private theorem integral_normalizedError_sq_le :
    (∫ x in Ioo (0 : ℝ) 10, normalizedError x ^ 2) ≤ 1 / 10 ^ 18 :=
  (integral_mono_ae integrableOn_normalizedError_sq integrableOn_squareMajorant
    ae_normalizedError_sq_le).trans integral_squareMajorant_le

/-- Restoring the origin factor costs at most the squared support radius. -/
private theorem derivativeError_sq_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (canonicalResidualDeriv x - candidateResidualDeriv x) ^ 2 ≤
      100 * normalizedError x ^ 2 := by
  have heq : canonicalResidualDeriv x - candidateResidualDeriv x =
      x * normalizedError x := by
    unfold normalizedError
    field_simp [hx.1.ne']
  rw [heq, mul_pow]
  apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [hx.1, hx.2]

/-- The ordinary derivative difference is square integrable on the support. -/
theorem integrableOn_derivativeError_sq :
    IntegrableOn (fun x ↦ (canonicalResidualDeriv x -
      candidateResidualDeriv x) ^ 2) (Ioo (0 : ℝ) 10) := by
  apply (integrableOn_normalizedError_sq.const_mul 100).mono'
  · exact (measurable_derivativeError.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs, abs_sq] using derivativeError_sq_le hx

/-- Unconditional square error for the unweighted derivative residual integral. -/
theorem integral_derivativeError_sq_le :
    (∫ x in (0 : ℝ)..10,
      (canonicalResidualDeriv x - candidateResidualDeriv x) ^ 2) ≤ 1 / 10 ^ 16 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ x in Ioo (0 : ℝ) 10, 100 * normalizedError x ^ 2 := by
      apply integral_mono_ae integrableOn_derivativeError_sq
        (integrableOn_normalizedError_sq.const_mul 100)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact derivativeError_sq_le hx
    _ = 100 * (∫ x in Ioo (0 : ℝ) 10, normalizedError x ^ 2) := integral_const_mul _ _
    _ ≤ 1 / 10 ^ 16 := by linarith [integral_normalizedError_sq_le]

/-- Unconditional square error for the derivative residual divided by `x` on the left half. -/
theorem integral_derivativeError_leftWeighted_sq_le :
    (∫ x in (0 : ℝ)..5,
      (canonicalResidualDeriv x - candidateResidualDeriv x) ^ 2 / x ^ 2) ≤ 1 / 10 ^ 18 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5),
    integral_Ioc_eq_integral_Ioo]
  have heq : (fun x : ℝ ↦
      (canonicalResidualDeriv x - candidateResidualDeriv x) ^ 2 / x ^ 2) =
      fun x ↦ normalizedError x ^ 2 := by
    funext x
    simp only [normalizedError, div_pow]
  rw [heq]
  apply (integral_mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by norm_num : (5 : ℝ) ≤ 10)) le_rfl)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
      integrableOn_normalizedError_sq).trans integral_normalizedError_sq_le

end DeGregorio.Certificates.Residual.DerivativeEnergyTransfer
