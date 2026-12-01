/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntegralEnergy
public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer.Integral

/-!
# Transferring derivative residual budgets

The candidate and canonical derivatives differ by a function with a certified
small L² norm. Young's inequality transfers a candidate quadrature budget with
any positive slack. The square-integrability domains and the error budgets
are proved here; the candidate quadrature bound remains the numerical input.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace DeGregorio.Certificates.Residual

open DerivativeEnergyTransfer

/-- The canonical derivative and its error give the candidate derivative an L² domain. -/
theorem memLp_candidateResidualDeriv :
    MemLp candidateResidualDeriv 2 (volume.restrict (Ioo (0 : ℝ) 10)) := by
  have hd : MemLp (fun x ↦ canonicalResidualDeriv x - candidateResidualDeriv x)
      2 (volume.restrict (Ioo (0 : ℝ) 10)) :=
    (memLp_two_iff_integrable_sq measurable_derivativeError.aestronglyMeasurable).mpr
      integrableOn_derivativeError_sq
  convert (memLp_canonicalResidualDeriv 10).sub hd using 1
  funext x
  simp only [Pi.sub_apply, sub_sub_cancel]

/-- Dividing by the origin coordinate preserves the candidate derivative's L² domain. -/
theorem memLp_candidateResidualDeriv_div :
    MemLp (fun x ↦ candidateResidualDeriv x / x) 2
      (volume.restrict (Ioo (0 : ℝ) 5)) := by
  have hf : MemLp (fun x ↦ canonicalResidualDeriv x / x) 2
      (volume.restrict (Ioo (0 : ℝ) 5)) := by
    apply (memLp_canonicalLeftNormalizedResidualDeriv 5).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [canonicalResidualDeriv_eq_leftNormalized]
    field_simp [hx.1.ne']
  have hd : MemLp normalizedError 2 (volume.restrict (Ioo (0 : ℝ) 5)) :=
    (memLp_two_iff_integrable_sq measurable_normalizedError.aestronglyMeasurable).mpr
      (integrableOn_normalizedError_sq.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))
  convert hf.sub hd using 1
  funext x
  simp only [Pi.sub_apply, normalizedError, sub_div, sub_sub_cancel]

/-- Young's inequality transfers a candidate IF5 budget to the canonical derivative. -/
theorem integral_canonicalResidualDeriv_sq_le_of_candidate {q η : ℝ}
    (hη : 0 < η)
    (hcandidate : (∫ x in (0 : ℝ)..10, candidateResidualDeriv x ^ 2) ≤ q) :
    (∫ x in (0 : ℝ)..10, canonicalResidualDeriv x ^ 2) ≤
      (1 + η) * q + (1 + η⁻¹) * (1 / 10 ^ 16) := by
  have he := integral_derivativeError_sq_le
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo] at hcandidate he ⊢
  exact integral_sq_le_of_difference hη (memLp_canonicalResidualDeriv 10).integrable_sq
    memLp_candidateResidualDeriv.integrable_sq integrableOn_derivativeError_sq hcandidate he

/-- Young's inequality transfers a candidate IF4 budget with its singular weight included. -/
theorem integral_canonicalResidualDeriv_leftWeighted_sq_le_of_candidate {q η : ℝ}
    (hη : 0 < η)
    (hcandidate : (∫ x in (0 : ℝ)..5, candidateResidualDeriv x ^ 2 / x ^ 2) ≤ q) :
    (∫ x in (0 : ℝ)..5, canonicalResidualDeriv x ^ 2 / x ^ 2) ≤
      (1 + η) * q + (1 + η⁻¹) * (1 / 10 ^ 18) := by
  have he := integral_derivativeError_leftWeighted_sq_le
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5),
    integral_Ioc_eq_integral_Ioo] at hcandidate he ⊢
  have hf : IntegrableOn (fun x ↦ (canonicalResidualDeriv x / x) ^ 2)
      (Ioo (0 : ℝ) 5) := by
    apply (memLp_canonicalLeftNormalizedResidualDeriv 5).integrable_sq.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [canonicalResidualDeriv_eq_leftNormalized]
    field_simp [hx.1.ne']
  have hd : IntegrableOn (fun x ↦
      (canonicalResidualDeriv x / x - candidateResidualDeriv x / x) ^ 2)
      (Ioo (0 : ℝ) 5) := by
    simpa only [normalizedError, sub_div] using
      integrableOn_normalizedError_sq.mono_set
        (Ioo_subset_Ioo le_rfl (by norm_num : (5 : ℝ) ≤ 10))
  simp only [← div_pow] at hcandidate ⊢
  simp only [← div_pow, sub_div] at he
  exact integral_sq_le_of_difference hη hf memLp_candidateResidualDeriv_div.integrable_sq
    hd hcandidate he

end DeGregorio.Certificates.Residual
