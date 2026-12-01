/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Integration.DerivativeEnergy
public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Table
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Integral
public import DeGregorio.Certificates.ScalarClosure

/-!
# The ordinary derivative residual integral

An affine model on each panel uses the checked derivative midpoint and regular
second derivative midpoint. The integrated remainder counts endpoint and knot
logarithms through their square integrals. The canonical transfer then uses
the independently proved derivative error.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- The derivative formula on a panel has the candidate's already proved L² domain. -/
private theorem memLp_deriv_candidatePanelResidual (i : Fin 8000) :
    MemLp (deriv (candidatePanelResidual i)) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))) := by
  have hg : MemLp candidateResidualDeriv 2 (volume.restrict (Ioc (0 : ℝ) 10)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact memLp_candidateResidualDeriv
  have hp := hg.mono_measure
    (Measure.restrict_mono (show Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) ⊆
        Ioc (0 : ℝ) 10 from by
      intro x hx
      have hs := mem_support_of_mem_referencePanel i ⟨hx.1.le, hx.2⟩
      exact ⟨lt_of_le_of_lt (by
        change (0 : ℝ) ≤ (i.val : ℝ) / 800
        positivity) hx.1, hs.2⟩) le_rfl)
  apply (memLp_congr_ae ?_).mpr hp
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (candidateResidualDeriv_eq_panel i hx).symm

/-- The square-integrability domain supplies the ordinary candidate derivative integral. -/
private theorem intervalIntegrable_candidateResidualDeriv_sq :
    IntervalIntegrable (fun x ↦ candidateResidualDeriv x ^ 2) volume 0 10 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).mpr
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact memLp_candidateResidualDeriv.integrable_sq

/-- Open-panel equality suffices to assemble the piecewise derivative integrals. -/
private theorem integral_candidateResidualDeriv_sq_eq_sum_panels :
    (∫ x in (0 : ℝ)..10, candidateResidualDeriv x ^ 2) =
      ∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        deriv (candidatePanelResidual i) x ^ 2 := by
  rw [← sum_integral_reference_panels_of_intervalIntegrable
    intervalIntegrable_candidateResidualDeriv_sq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [intervalIntegral.integral_of_le (referenceMesh.panelLeft_lt_panelRight i).le,
    integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [candidateResidualDeriv_eq_panel i hx]

/-- A cellwise affine model preserves the small midpoint residual while integrating its slope. -/
private theorem integral_deriv_candidatePanelResidual_sq_le (i : Fin 8000) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      deriv (candidatePanelResidual i) x ^ 2) ≤
      (3 / 2) * ((1 / 800) * deriv (candidatePanelResidual i) (referenceMidpointQ i) ^ 2 +
        (1 / 800) ^ 3 / 12 * regularResidualSecond i (referenceMidpointQ i) ^ 2) +
      (3 * (1 / 800) ^ 2 / 8) *
        (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          (deriv (deriv (candidatePanelResidual i)) x -
            regularResidualSecond i (referenceMidpointQ i)) ^ 2) := by
  have h := integral_sq_le_midpoint_affine_deriv_energy
    (g := deriv (candidatePanelResidual i))
    (r := regularResidualSecond i (referenceMidpointQ i)) (η := 1 / 2)
    (referenceMesh.panelLeft_lt_panelRight i) (by norm_num)
    (fun x hx ↦ (hasDerivAt_deriv_candidatePanelResidual i hx).differentiableAt)
    (memLp_deriv_candidatePanelResidual i) (memLp_second_deriv_candidatePanelResidual i)
  rw [← referenceMidpointQ_eq_panel_midpoint, referenceMesh_panel_width] at h
  norm_num at h ⊢
  exact h

/-- The checked first-derivative midpoint sum leaves room for the second-derivative remainder. -/
private theorem integral_candidateResidualDeriv_sq_le_of_second_derivative_bounds
    (hmid : (1 / 800 : ℝ) *
      (∑ i : Fin 8000, regularResidualSecond i (referenceMidpointQ i) ^ 2) ≤ 1 / 500)
    (hrem : (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (deriv (deriv (candidatePanelResidual i)) x -
        regularResidualSecond i (referenceMidpointQ i)) ^ 2) ≤ 7 / 1000) :
    (∫ x in (0 : ℝ)..10, candidateResidualDeriv x ^ 2) ≤ 39 / (2 * 10 ^ 9) := by
  rw [integral_candidateResidualDeriv_sq_eq_sum_panels]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_deriv_candidatePanelResidual_sq_le i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hd := DerivativeSquares.ordinary_midpoint_square_sum_le
  simp only [one_mul] at hd
  linarith

/-- All checked midpoint rows and the integrated remainder bound the candidate IF5 integral
`∫₀¹⁰ F_c'²` by `39/(2 · 10⁹)`. -/
theorem integral_candidateResidualDeriv_sq_le :
    (∫ x in (0 : ℝ)..10, candidateResidualDeriv x ^ 2) ≤ 39 / (2 * 10 ^ 9) :=
  integral_candidateResidualDeriv_sq_le_of_second_derivative_bounds
    SecondDerivativeSquares.ordinary_midpoint_square_sum_le
    sum_integral_second_deriv_sub_midpoint_sq_le

/-- The canonical derivative satisfies the whole-support budget `IF5 ≤ 2 · 10⁻⁸`. -/
theorem integral_canonicalResidualDeriv_sq_le :
    (∫ x in (0 : ℝ)..10, canonicalResidualDeriv x ^ 2) ≤ derivativeIntegralUpper := by
  have h := integral_canonicalResidualDeriv_sq_le_of_candidate
    (η := 1 / 1000) (by norm_num) integral_candidateResidualDeriv_sq_le
  norm_num [derivativeIntegralUpper] at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution
