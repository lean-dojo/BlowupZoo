/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Integration.DerivativeEnergy
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.InteriorEnergy
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Tail

/-!
# Affine midpoint quadrature on the 799 interior cells

The square of the affine midpoint model integrates exactly. Applying the
derivative-energy midpoint inequality twice makes the curvature contribution
fourth order in the mesh width. The curvature and midpoint value budgets
are discharged here; only the explicitly displayed midpoint slope sum
remains in the final estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The arithmetic midpoint is the same rational node used by the checked tables. -/
private theorem interiorPanel_midpoint (i : Fin 799) :
    (referenceMesh.panelLeft (interiorPanel i) + referenceMesh.panelRight (interiorPanel i)) / 2 =
      (referenceMidpointQ (interiorPanel i) : ℝ) := by
  rw [interiorPanel_left, interiorPanel_right]
  simp only [referenceMidpointQ, interiorPanel, Fin.val_castAdd, Fin.val_succ]
  push_cast
  cas

/-- The affine midpoint model uses the value and slope, with an L² curvature remainder. -/
private theorem integral_candidateLeftNormalizedResidual_sq_interiorPanel_le (i : Fin 799) :
    (∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight (interiorPanel i),
      candidateLeftNormalizedResidual x ^ 2) ≤
        (51 / 50) * ((1 / 800) *
          candidateLeftNormalizedResidual (referenceMidpointQ (interiorPanel i)) ^ 2 +
            (1 / 800) ^ 3 / 12 *
              deriv candidateLeftNormalizedResidual (referenceMidpointQ (interiorPanel i)) ^ 2) +
          51 * (1 / 800) ^ 4 / 64 *
            ∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight
              (interiorPanel i),
              deriv (deriv (dividedCandidatePanelResidual (interiorPanel i))) x ^ 2 := by
  have hab : referenceMesh.panelLeft (interiorPanel i) < referenceMesh.panelRight
    (interiorPanel i) :=
    by linarith [interiorPanel_width i]
  have hd (x : ℝ) (hx : x ∈ Ioo (referenceMesh.panelLeft (interiorPanel i))
      (referenceMesh.panelRight (interiorPanel i))) :
      DifferentiableAt ℝ (dividedCandidatePanelResidual (interiorPanel i)) x := by
    have h := interiorPanel_subset i (Ioo_subset_Icc_self hx)
    exact (hasDerivAt_dividedCandidatePanelResidual (interiorPanel i)
      ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.1])).differentiableAt
  have hd' (x : ℝ) (hx : x ∈ Ioo (referenceMesh.panelLeft (interiorPanel i))
      (referenceMesh.panelRight (interiorPanel i))) :
      DifferentiableAt ℝ (deriv (dividedCandidatePanelResidual (interiorPanel i))) x :=
    (hasDerivAt_deriv_dividedCandidatePanelResidual (interiorPanel i) hx).differentiableAt
  have hb := integral_sq_le_midpoint_affine_deriv_energy (η := 1 / 50)
    (r := deriv (dividedCandidatePanelResidual (interiorPanel i))
      ((referenceMesh.panelLeft (interiorPanel i) + referenceMesh.panelRight
        (interiorPanel i)) / 2))
    hab (by norm_num) hd (memLp_dividedCandidatePanelResidual i)
    (memLp_deriv_dividedCandidatePanelResidual i)
  have hr := integral_sub_midpoint_sq_le_deriv_energy hab hd'
    (memLp_deriv_dividedCandidatePanelResidual i) (memLp_deriv_two_dividedCandidatePanelResidual i)
  have hm := referenceMidpoint_mem_panel (interiorPanel i)
  have hx0 : (referenceMidpointQ (interiorPanel i) : ℝ) ≠ 0 := by
    have h := interiorPanel_subset i (Ioo_subset_Icc_self hm)
    linarith [h.1]
  have heq : (∫ x in referenceMesh.panelLeft (interiorPanel
    i)..referenceMesh.panelRight (interiorPanel i),
      dividedCandidatePanelResidual (interiorPanel i) x ^ 2) =
        ∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight
          (interiorPanel i),
          candidateLeftNormalizedResidual x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    have h := interiorPanel_subset i hx
    dsimp only
    rw [dividedCandidatePanelResidual_eq_normalized (interiorPanel i) hx (by linarith [h.1])]
  rw [heq, interiorPanel_width, interiorPanel_midpoint,
    dividedCandidatePanelResidual_eq_normalized (interiorPanel i) (Ioo_subset_Icc_self hm) hx0,
    deriv_dividedCandidatePanelResidual_midpoint] at hb
  rw [interiorPanel_width, interiorPanel_midpoint,
    deriv_dividedCandidatePanelResidual_midpoint] at hr
  norm_num at hb hr ⊢
  linarith

/-- Dropping nonnegative rows from the existing table bounds the interior midpoint values. -/
private theorem candidate_interior_midpoint_square_sum_le :
    (1 / 800 : ℝ) * (∑ i : Fin 799,
      candidateLeftNormalizedResidual (referenceMidpointQ (interiorPanel i)) ^ 2) ≤
        739 / 10 ^ 12 := by
  have h := candidate_normalized_left_midpoint_square_sum_le
  rw [Fin.sum_univ_add (a := 800) (b := 3200)] at h
  have heq (i : Fin 800) :
      (i.castAdd 3200).castAdd 4000 = i.castAdd 7200 := by ext; rfl
  simp only [heq] at h
  have hn : 0 ≤ ∑ i : Fin 3200,
      candidateLeftNormalizedResidual (referenceMidpointQ ((Fin.natAdd 800 i).castAdd 4000)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfirst : (1 / 800 : ℝ) * (∑ i : Fin 800,
      candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 7200)) ^ 2) ≤
        739 / 10 ^ 12 := by linarith
  rw [Fin.sum_univ_succ] at hfirst
  dsimp only [interiorPanel]
  linarith [sq_nonneg
    (candidateLeftNormalizedResidual (referenceMidpointQ ((0 : Fin 800).castAdd 7200)))]

/-- All analytic and midpoint-value errors are certified; the slope sum remains explicit. -/
theorem integral_candidateLeftNormalizedResidual_sq_interior_le_midpointSlopes :
    (∫ x in (1 / 800 : ℝ)..1, candidateLeftNormalizedResidual x ^ 2) ≤
      (51 / 50) * (739 / 10 ^ 12 + (1 / 800) ^ 3 / 12 *
        ∑ i : Fin 799,
          deriv candidateLeftNormalizedResidual (referenceMidpointQ (interiorPanel i)) ^ 2) +
        51 * (1 / 800) ^ 4 / 64 * 10 := by
  have hi : IntervalIntegrable (fun x ↦ candidateLeftNormalizedResidual x ^ 2)
      volume (1 / 800) 1 :=
    intervalIntegrable_normalized_sq
      (by norm_num : (1 / 800 : ℝ) ∈ Icc (0 : ℝ) 5)
      (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 5)
  rw [← sum_integral_interiorPanel hi]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_candidateLeftNormalizedResidual_sq_interiorPanel_le i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hv := candidate_interior_midpoint_square_sum_le
  have hc := sum_integral_deriv_two_dividedCandidatePanelResidual_sq_le
  norm_num at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
