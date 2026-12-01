/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.ProfileJets
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.SourceVariation

/-!
# Variation of the divided cubic jets

The exact coefficient envelopes control the complete left-half panels.
The mean value estimates use only positive target coordinates, so no artificial
continuity condition is imposed on the totalized quotient at zero.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- The first 4000 closed paper panels lie in the left half. -/
theorem referencePanel_subset_left_half (i : Fin 4000) :
    Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000)) ⊆ Icc (0 : ℝ) 5 := by
  intro x hx
  have hl : (i.val : ℝ) / 800 ≤ x := hx.1
  have hr : x ≤ (i.val + 1 : ℝ) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Fin.val_castAdd, Nat.cast_add, Nat.cast_one] using hx.2
  have hi : (i.val : ℝ) + 1 ≤ 4000 := by
    exact_mod_cast (show i.val + 1 ≤ 4000 by omega)
  exact ⟨le_trans (by positivity) hl, by linarith⟩

/-- The divided cubic has its checked `9/32` Lipschitz constant on each positive panel. -/
theorem abs_dividedCandidatePanel_sub_le (i : Fin 4000) {x m : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hx0 : 0 < x)
    (hm : m ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hm0 : 0 < m) :
    |dividedCandidatePanel (i.castAdd 4000) x - dividedCandidatePanel (i.castAdd 4000) m| ≤
      (9 / 32) * |x - m| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (hy : y ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)) ∩ Ioi (0 : ℝ)) ↦
      (hasDerivAt_dividedCandidatePanel (i.castAdd 4000) hy.2.ne').differentiableAt)
    (fun y (hy : y ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)) ∩ Ioi (0 : ℝ)) ↦
      show ‖deriv (dividedCandidatePanel (i.castAdd 4000)) y‖ ≤ (9 / 32 : ℝ) by
      rw [Real.norm_eq_abs]
      exact abs_deriv_dividedCandidatePanel_le i hy.1 hy.2)
    ((convex_Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))).inter (convex_Ioi (0 : ℝ))) ⟨hm, hm0⟩ ⟨hx, hx0⟩

/-- The first divided jet varies by at most `0.055` times the target displacement. -/
theorem abs_deriv_dividedCandidatePanel_sub_le (i : Fin 4000) {x m : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hx0 : 0 < x)
    (hm : m ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hm0 : 0 < m) :
    |deriv (dividedCandidatePanel (i.castAdd 4000)) x -
      deriv (dividedCandidatePanel (i.castAdd 4000)) m| ≤ (11 / 200) * |x - m| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (hy : y ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)) ∩ Ioi (0 : ℝ)) ↦
      (hasDerivAt_deriv_dividedCandidatePanel (i.castAdd 4000) hy.2.ne').differentiableAt)
    (fun y (hy : y ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
        (referenceMesh.panelRight (i.castAdd 4000)) ∩ Ioi (0 : ℝ)) ↦
      show ‖deriv (deriv (dividedCandidatePanel (i.castAdd 4000))) y‖ ≤
        (11 / 200 : ℝ) by
      rw [Real.norm_eq_abs]
      exact abs_deriv_two_dividedCandidatePanel_le i hy.1 hy.2)
    ((convex_Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))).inter (convex_Ioi (0 : ℝ))) ⟨hm, hm0⟩ ⟨hx, hx0⟩

/-- The third jet bounds the curvature change of each profile panel. -/
theorem abs_candidate_second_jet_sub_le (i : Fin 4000) (x m : ℝ) :
    |(profilePanel GlobalReplay.candidateSlopes (i.castAdd 4000)).derivative.derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes (i.castAdd 4000)).derivative.derivative.eval m| ≤
        (1 / 7) * |x - m| := by
  have hb := abs_third_jet_le (i.castAdd 4000) (by simp only [Fin.val_castAdd]; omega)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (_ : y ∈ (univ : Set ℝ)) ↦
      (Polynomial.hasDerivAt
        (profilePanel GlobalReplay.candidateSlopes (i.castAdd 4000)).derivative.derivative
        y).differentiableAt)
    (fun y (_ : y ∈ (univ : Set ℝ)) ↦ show
        ‖deriv (profilePanel GlobalReplay.candidateSlopes
          (i.castAdd 4000)).derivative.derivative.eval y‖ ≤ (1 / 7 : ℝ) by
      rw [(Polynomial.hasDerivAt
        (profilePanel GlobalReplay.candidateSlopes (i.castAdd 4000)).derivative.derivative
        y).deriv, Real.norm_eq_abs, ThirdSource.third_jet_eval]
      exact hb)
    convex_univ (mem_univ m) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
