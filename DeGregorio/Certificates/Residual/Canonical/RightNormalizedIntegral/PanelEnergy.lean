/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelErrorBudget
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelErrorIntegral

/-!
# Assembling the ordinary right-panel energies

The quadratic models need not agree across panel boundaries: each is integrated
on its own panel. Young's inequality combines their total squared norm with the
separately certified error budget. Only the continuous candidate residual is
then assembled into one integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The 3,999 panels from five to the start of the logarithmic endpoint panel. -/
def ordinaryPanel (i : Fin 3999) : Fin 8000 :=
  (Fin.natAdd 4000 i).castAdd 1

/-- Each ordinary right panel has index at least 4,000 and strictly below 7,999. -/
theorem ordinaryPanel_bounds (i : Fin 3999) :
    4000 ≤ (ordinaryPanel i).val ∧ (ordinaryPanel i).val < 7999 := by
  simp only [ordinaryPanel, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- Continuity of each model supplies its squared integral on its own panel. -/
private theorem intervalIntegrable_normalizedResidualModel_sq (i : Fin 8000)
    (hi : i.val < 7999) :
    IntervalIntegrable (fun x ↦ normalizedResidualModel i x ^ 2) volume
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    ((continuousOn_normalizedResidualModel i hi).pow 2)

/-- Young's inequality separates a panel model from its approximation error. -/
private theorem integral_candidate_sq_panel_le (i : Fin 8000) (hi : i.val < 7999) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      candidateRightNormalizedResidual x ^ 2) ≤
        (25 / 24) * (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          normalizedResidualModel i x ^ 2) +
        25 * (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          (candidateRightNormalizedResidual x - normalizedResidualModel i x) ^ 2) := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  have hm := intervalIntegrable_normalizedResidualModel_sq i hi
  have he := intervalIntegrable_normalizedResidual_sub_model_sq i hi
  calc
    _ ≤ ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        (25 / 24) * normalizedResidualModel i x ^ 2 +
          25 * (candidateRightNormalizedResidual x - normalizedResidualModel i x) ^ 2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab
        (intervalIntegrable_candidateRightNormalizedResidual_sq _ _)
        ((hm.const_mul _).add (he.const_mul _))
      intro x _
      have h := two_mul_le_add_mul_sq
        (a := normalizedResidualModel i x)
        (b := candidateRightNormalizedResidual x - normalizedResidualModel i x)
        (by norm_num : (0 : ℝ) < 1 / 24)
      norm_num at h
      nlinarith only [h]
    _ = _ := by
      rw [intervalIntegral.integral_add (hm.const_mul _) (he.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The already checked error budget bounds the sum of the panel errors. -/
private theorem sum_integral_normalizedResidual_sub_model_sq_le :
    (∑ i : Fin 3999,
      ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight (ordinaryPanel i),
        (candidateRightNormalizedResidual x - normalizedResidualModel (ordinaryPanel i) x) ^ 2) ≤
      125 / 10 ^ 13 := by
  apply le_trans _ normalizedErrorSlope_sq_sum_le
  apply Finset.sum_le_sum
  intro i _
  have he : 7999 - (ordinaryPanel i).val = 3999 - i.val := by
    simp only [ordinaryPanel, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simpa only [he] using integral_normalizedResidual_sub_model_sq_le (ordinaryPanel i)
    (ordinaryPanel_bounds i).1 (ordinaryPanel_bounds i).2

/-- Adjacent panels assemble the continuous candidate residual on the ordinary right region. -/
private theorem integral_candidate_sq_ordinary_eq_sum :
    (∫ x in (5 : ℝ)..(7999 / 800), candidateRightNormalizedResidual x ^ 2) =
      ∑ i : Fin 3999,
        ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight
          (ordinaryPanel i),
          candidateRightNormalizedResidual x ^ 2 := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 3999)
    (a := fun k ↦ (4000 + (k : ℝ)) / 800)
    (f := fun x ↦ candidateRightNormalizedResidual x ^ 2) (μ := volume)
    (fun _ _ ↦ intervalIntegrable_candidateRightNormalizedResidual_sq _ _)
  rw [Finset.sum_range] at hsum
  have hl (i : Fin 3999) :
      (4000 + (i.val : ℝ)) / 800 = referenceMesh.panelLeft (ordinaryPanel i) := by
    simp [ordinaryPanel, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]
  have hr (i : Fin 3999) :
      (4000 + ((i.val + 1 : ℕ) : ℝ)) / 800 =
        referenceMesh.panelRight (ordinaryPanel i) := by
    simp [ordinaryPanel, referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot, add_assoc]
  simp only [hl, hr] at hsum
  norm_num at hsum
  exact hsum.symm

/-- A bound on the piecewise quadratic models transfers to the ordinary-region integral. -/
theorem integral_candidate_sq_ordinary_le_of_model {q : ℝ}
    (hmodel : (∑ i : Fin 3999,
      ∫ x in referenceMesh.panelLeft (ordinaryPanel i)..referenceMesh.panelRight (ordinaryPanel i),
        normalizedResidualModel (ordinaryPanel i) x ^ 2) ≤ q) :
    (∫ x in (5 : ℝ)..(7999 / 800), candidateRightNormalizedResidual x ^ 2) ≤
      (25 / 24) * q + 25 * (125 / 10 ^ 13) := by
  rw [integral_candidate_sq_ordinary_eq_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    integral_candidate_sq_panel_le (ordinaryPanel i) (ordinaryPanel_bounds i).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hmodel (by norm_num))
    (mul_le_mul_of_nonneg_left sum_integral_normalizedResidual_sub_model_sq_le (by norm_num)))

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
