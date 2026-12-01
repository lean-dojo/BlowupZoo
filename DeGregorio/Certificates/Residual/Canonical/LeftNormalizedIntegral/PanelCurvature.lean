/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.PanelResidual
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJetEnergy
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.JumpEnergy
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ProfileLipschitz

/-!
# Whole-panel normalized residual curvature

The regular curvature is bounded by `1 + 3 qᵢ`, where the integrated square of
this exact coefficient envelope is certified separately. The only remaining
singular term is the divided velocity jump, whose integrated square is
already controlled. These estimates hold throughout the open cells.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Each exact reciprocal coefficient bounds the third divided profile jet over its whole cell. -/
private theorem abs_deriv_three_dividedCandidatePanel_le_coefficient (i : Fin 800)
    (hi : 0 < i.val) {x : ℝ}
    (hx : referenceMesh.panelLeft (i.castAdd 7200) ≤ x) :
    |deriv (deriv (deriv (dividedCandidatePanel (i.castAdd 7200)))) x| ≤
      (originThirdPanelBound i : ℝ) := by
  have hl : (0 : ℝ) < (i.val : ℝ) / 800 := by positivity
  have hx0 : 0 < x := hl.trans_le hx
  rw [(hasDerivAt_deriv_two_dividedCandidatePanel _ hx0.ne').deriv,
    abs_div, abs_mul, abs_of_pos (pow_pos hx0 4)]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  unfold originThirdPanelBound
  push_cast
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _))
    (pow_pos hl 4) (pow_le_pow_left₀ hl.le hx 4)

/-- Removing the jump term leaves the certified regular panel envelope. -/
private theorem abs_deriv_two_dividedCandidatePanelResidual_sub_jump_le (i : Fin 800)
    (hi : 0 < i.val) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft (i.castAdd 7200))
      (referenceMesh.panelRight (i.castAdd 7200))) :
    |deriv (deriv (dividedCandidatePanelResidual (i.castAdd 7200))) x -
      candidateDividedThirdJump x * dividedCandidatePanel (i.castAdd 7200) x| ≤
        1 + 3 * (originThirdPanelBound i : ℝ) := by
  have hil : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hir : (i.val : ℝ) + 1 ≤ 800 := by exact_mod_cast i.isLt
  have hl : (i.val : ℝ) / 800 < x := hx.1
  have hr : x < (i.val + 1 : ℝ) / 800 := by
    simpa [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot] using hx.2
  have hxI : x ∈ Icc (1 / 800 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := by linarith [hxI.1]
  have hp := abs_dividedCandidatePanel_le (i.castAdd 7200) (Ioo_subset_Icc_self hx) hx0
  have hp₁ := abs_deriv_dividedCandidatePanel_le i (Ioo_subset_Icc_self hx) hx0
  have hp₂ := abs_deriv_two_dividedCandidatePanel_le i (Ioo_subset_Icc_self hx) hx0
  have hp₃ := abs_deriv_three_dividedCandidatePanel_le_coefficient i hi hx.1.le
  have hv₁ := abs_deriv_dividedCandidateVelocity_origin_le hx0
    (hxI.2.trans (by norm_num : (1 : ℝ) ≤ 5))
  have hv₂ := abs_deriv_two_dividedCandidateVelocity_interior_le hxI
  have hv₃ := abs_deriv_three_dividedCandidateVelocity_sub_jump_le
    (i.castAdd 7200) hx hxI.2
  have ht := abs_candidate_divided_transport_origin_le hx0
    (hxI.2.trans (by norm_num : (1 : ℝ) ≤ 5))
  rw [(hasDerivAt_deriv_dividedCandidatePanelResidual (i.castAdd 7200) hx).deriv]
  have halg (v₃ p v₂ p₁ v₁ p₂ t p₃ j : ℝ) :
      v₃ * p + v₂ * p₁ - v₁ * p₂ - t * p₃ - j * p =
        ((v₃ - j) * p + v₂ * p₁) - v₁ * p₂ - t * p₃ := by cas
  rw [halg]
  have htriangle (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| :=
    (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have h₁ := mul_le_mul hv₃ hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have h₂ := mul_le_mul hv₂ hp₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h₃ := mul_le_mul hv₁ hp₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have h₄ := mul_le_mul ht hp₃ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  apply (htriangle _ _ _ _).trans
  simp only [abs_mul]
  linarith

/-- The squared curvature is dominated by an integrable coefficient and jump envelope. -/
theorem deriv_two_dividedCandidatePanelResidual_sq_le (i : Fin 800)
    (hi : 0 < i.val) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft (i.castAdd 7200))
      (referenceMesh.panelRight (i.castAdd 7200))) :
    deriv (deriv (dividedCandidatePanelResidual (i.castAdd 7200))) x ^ 2 ≤
      (3 / 2) * (1 + 3 * (originThirdPanelBound i : ℝ)) ^ 2 +
        4 * candidateDividedThirdJump x ^ 2 := by
  have hx0 : 0 < x := by
    have hl : (0 : ℝ) ≤ referenceMesh.panelLeft (i.castAdd 7200) := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact hl.trans_lt hx.1
  have hp := abs_dividedCandidatePanel_le (i.castAdd 7200) (Ioo_subset_Icc_self hx) hx0
  have hr := abs_deriv_two_dividedCandidatePanelResidual_sub_jump_le i hi hx
  have hq : (0 : ℝ) ≤ (originThirdPanelBound i : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr (originThirdPanelBound_nonneg i)
  have hrs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hr
  rw [sq_abs] at hrs
  have hps := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hp
  rw [sq_abs] at hps
  have hmul := mul_le_mul_of_nonneg_left hps (sq_nonneg (candidateDividedThirdJump x))
  generalize deriv (deriv (dividedCandidatePanelResidual (i.castAdd 7200))) x = z at *
  generalize candidateDividedThirdJump x = j at *
  generalize dividedCandidatePanel (i.castAdd 7200) x = p at *
  generalize (originThirdPanelBound i : ℝ) = q at *
  nlinarith [sq_nonneg (z - 3 * (j * p)), sq_nonneg j]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
