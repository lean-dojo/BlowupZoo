/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Curvature
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Model
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Transfer

/-!
# Comparison with the normalized candidate residual

The reaction error contributes `E r |P/(x-10)|`, and the transport error
contributes `E r |P'|/2`. Both polynomial factors have the already proved
bound `501/500`. The resulting linear error can be combined with the signed
logarithmic envelope by Young's inequality.
-/

@[expose] public noncomputable section

open Set PDE.Analysis DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes

/-- The normalized residual differs from the endpoint model by a small linear error. -/
private theorem abs_candidateRightNormalizedResidual_sub_model_le {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) (1 / 800)) :
    |candidateRightNormalizedResidual (10 - r) - residualModel r| ≤
      (19539 / 5000000) * r := by
  have hx : 10 - r ∈ Ioo (7999 / 800 : ℝ) 10 := by
    constructor <;> linarith [hr.1, hr.2]
  have hA := abs_reaction_sub_model_le hx
  have hB := abs_transport_sub_model_le hx
  simp only [sub_sub_cancel] at hA hB
  have hS := abs_quotientPolynomial_le (Ioo_subset_Icc_self hr)
  have hT := abs_derivativePolynomial_le (Ioo_subset_Icc_self hr)
  have hdiv :
      |(candidateNormalization * (10 - r) + uc (10 - r) -
        rightLogPrimitive 10 reaction curvatureConstant logCoefficient (10 - r)) / r| ≤
          (13 / 10000) * r := by
    rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
    nlinarith only [hB]
  have he :
      candidateRightNormalizedResidual (10 - r) - residualModel r =
        (candidateNormalization + deriv uc (10 - r) -
          rightLogSlope 10 reaction curvatureConstant logCoefficient (10 - r)) *
            quotientPolynomial r +
        ((candidateNormalization * (10 - r) + uc (10 - r) -
          rightLogPrimitive 10 reaction curvatureConstant logCoefficient (10 - r)) / r) *
            derivativePolynomial r := by
    rw [candidateRightNormalizedResidual_eq_panel (Fin.last 7999) (mem_last_panel hx),
      residualModel_eq hr.1.ne']
    unfold candidatePanelResidual
    rw [profilePanel_last_eq, derivative_profilePanel_last_eq]
    cas using hr.1
  rw [he]
  calc
    _ ≤ |candidateNormalization + deriv uc (10 - r) -
          rightLogSlope 10 reaction curvatureConstant logCoefficient (10 - r)| *
            |quotientPolynomial r| +
        |(candidateNormalization * (10 - r) + uc (10 - r) -
          rightLogPrimitive 10 reaction curvatureConstant logCoefficient (10 - r)) / r| *
            |derivativePolynomial r| := by
      simpa only [abs_mul] using abs_add_le
        ((candidateNormalization + deriv uc (10 - r) -
          rightLogSlope 10 reaction curvatureConstant logCoefficient (10 - r)) *
            quotientPolynomial r)
        (((candidateNormalization * (10 - r) + uc (10 - r) -
          rightLogPrimitive 10 reaction curvatureConstant logCoefficient (10 - r)) / r) *
            derivativePolynomial r)
    _ ≤ ((13 / 5000) * r) * (501 / 500) +
        ((13 / 10000) * r) * (501 / 500) := by
      exact add_le_add
        (mul_le_mul hA hS (abs_nonneg _) (mul_nonneg (by norm_num) hr.1.le))
        (mul_le_mul hdiv hT (abs_nonneg _) (mul_nonneg (by norm_num) hr.1.le))
    _ = (19539 / 5000000) * r := by cas

/-- The squared residual is dominated by two integrable, explicit endpoint terms. -/
theorem candidateRightNormalizedResidual_sq_le {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) (1 / 800)) :
    candidateRightNormalizedResidual (10 - r) ^ 2 ≤
      (101 / 100) * envelope r ^ 2 + 101 * ((19539 / 5000000) * r) ^ 2 := by
  have hm := abs_residualModel_le hr
  have hd := abs_candidateRightNormalizedResidual_sub_model_le hr
  have hm2 := pow_le_pow_left₀ (abs_nonneg (residualModel r)) hm 2
  have hd2 := pow_le_pow_left₀
    (abs_nonneg (candidateRightNormalizedResidual (10 - r) - residualModel r)) hd 2
  simp only [sq_abs] at hm2 hd2
  have hy := two_mul_le_add_mul_sq (a := residualModel r)
    (b := candidateRightNormalizedResidual (10 - r) - residualModel r)
    (by norm_num : (0 : ℝ) < 1 / 100)
  norm_num only at hy
  nlinarith only [hy, hm2, hd2]

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
