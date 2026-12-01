/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.JumpVariation
public import DeGregorio.Certificates.Residual.Quadrature.LeftHalfPanels

/-!
# Domains and partition for the left weighted derivative

The existing candidate domain includes the singular origin weight.
Panel identities hold almost everywhere, which suffices for the exact
partition and does not impose a value on the quotient at zero.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

/-- The candidate weighted derivative square is integrable on the whole left half. -/
private theorem intervalIntegrable_candidateResidualDeriv_leftWeighted_sq :
    IntervalIntegrable (fun x ↦ (candidateResidualDeriv x / x) ^ 2) volume 0 5 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 5)).2
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact memLp_candidateResidualDeriv_div.integrable_sq

/-- Restricting the weighted domain gives the quotient on each left panel. -/
theorem memLp_normalized_residual_derivative (i : Fin 4000) :
    MemLp (fun x ↦ deriv (candidatePanelResidual (i.castAdd 4000)) x / x) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)))) := by
  apply (memLp_two_iff_integrable_sq
    ((measurable_deriv _).div measurable_id).aestronglyMeasurable).2
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (referenceMesh.panelLeft_lt_panelRight (i.castAdd 4000)).le).1
    (intervalIntegrable_referenceLeftPanel
      intervalIntegrable_candidateResidualDeriv_leftWeighted_sq i)
  apply hi.congr
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [candidateResidualDeriv_eq_panel (i.castAdd 4000) hx]
  rfl

/-- The jump logarithms retain their L² domain on each panel. -/
theorem memLp_candidateThirdBoundaryError_panel (i : Fin 8000) :
    MemLp candidateThirdBoundaryError 2
      (volume.restrict (Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))) := by
  apply memLp_candidateThirdBoundaryError.mono_measure
  apply Measure.restrict_mono ?_ le_rfl
  intro x hx
  have hs := mem_support_of_mem_referencePanel i ⟨hx.1.le, hx.2⟩
  exact ⟨lt_of_le_of_lt (by
    change (0 : ℝ) ≤ (i.val : ℝ) / 800
    positivity) hx.1, hs.2⟩

/-- Whole-support jump energy can be restricted before telescoping the left panels. -/
theorem intervalIntegrable_candidateThirdBoundaryError_sq_left :
    IntervalIntegrable (fun x ↦ candidateThirdBoundaryError x ^ 2) volume 0 5 := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 10)).2 memLp_candidateThirdBoundaryError.integrable_sq
  exact h.mono_set (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl (by norm_num))

/-- The left jump energy is bounded by the checked whole-support energy. -/
theorem integral_candidateThirdBoundaryError_sq_left_le :
    (∫ x in (0 : ℝ)..5, candidateThirdBoundaryError x ^ 2) ≤ 1 / 10 ^ 13 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 10)).2 memLp_candidateThirdBoundaryError.integrable_sq
  exact (intervalIntegral.integral_mono_interval le_rfl (by norm_num : (0 : ℝ) ≤ 5)
    (by norm_num : (5 : ℝ) ≤ 10) (Eventually.of_forall fun x ↦ sq_nonneg _) hi).trans
      integral_candidateThirdBoundaryError_sq_le

/-- Exact left-half assembly uses the open-panel identity. -/
theorem integral_candidateResidualDeriv_leftWeighted_sq_eq_sum :
    (∫ x in (0 : ℝ)..5, candidateResidualDeriv x ^ 2 / x ^ 2) =
      ∑ i : Fin 4000, ∫ x in referenceMesh.panelLeft (i.castAdd 4000)..
        referenceMesh.panelRight (i.castAdd 4000),
        (deriv (candidatePanelResidual (i.castAdd 4000)) x / x) ^ 2 := by
  simp only [← div_pow]
  rw [← sum_integral_reference_left_panels_of_intervalIntegrable
    intervalIntegrable_candidateResidualDeriv_leftWeighted_sq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [intervalIntegral.integral_of_le
    (referenceMesh.panelLeft_lt_panelRight (i.castAdd 4000)).le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [candidateResidualDeriv_eq_panel (i.castAdd 4000) hx]

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
