/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Identity
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.VelocityPrimitive
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.CurvatureVariation
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.ProfileVariation
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table

/-!
# Variation of the cancelled normalized second residual

The four terms of the exact divided-jet identity retain their small
coefficient bounds. The jump logarithms are accounted for in velocity
increments and remain separate in the final residual derivative.
-/

@[expose] public noncomputable section

open Set CAS.Splines DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

private theorem abs_product_sub_le {a b c d A B C D : ℝ}
    (ha : |a - c| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |b - d| ≤ D) :
    |a * b - c * d| ≤ A * B + C * D := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |a - c| * |b| + |c| * |b - d| := by
      simpa only [abs_mul] using abs_add_le ((a - c) * b) (c * (b - d))
    _ ≤ _ := add_le_add
      (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc))

/-- Every positive half-cell has the regular normalized residual modulus `1/560`. -/
theorem abs_normalizedRegularResidualSecond_sub_midpoint_le (i : Fin 4000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) :
    |normalizedRegularResidualSecond (i.castAdd 4000) x -
      normalizedRegularResidualSecond (i.castAdd 4000)
        (referenceMidpointQ (i.castAdd 4000))| ≤ 1 / 560 := by
  let k := i.castAdd 4000
  let m : ℝ := referenceMidpointQ k
  let δ := |x - m|
  have hxc : x ∈ Icc (referenceMesh.panelLeft k) (referenceMesh.panelRight k) := ⟨hx.1.le, hx.2.le⟩
  have hmc := referenceMidpoint_mem_panel k
  have hxm := abs_sub_referenceMidpoint_le k hxc
  have hx5 := referencePanel_subset_left_half i hxc
  have hm5 := referencePanel_subset_left_half i ⟨hmc.1.le, hmc.2.le⟩
  have hl : (0 : ℝ) ≤ referenceMesh.panelLeft k := by
    change 0 ≤ (k.val : ℝ) / 800
    positivity
  have hx0 : 0 < x := hl.trans_lt hx.1
  have hm0 : 0 < m := hl.trans_lt hmc.1
  have h₁ := abs_product_sub_le
    (abs_candidateRegularThirdVelocity_sub_le hx5 hm5 hxm)
    (abs_dividedCandidatePanel_le k hxc hx0)
    (abs_candidateRegularThirdVelocity_le hm5)
    (abs_dividedCandidatePanel_sub_le i hxc hx0 ⟨hmc.1.le, hmc.2.le⟩ hm0)
  have h₂ := abs_product_sub_le
    (abs_candidateVelocityCurvature_sub_le hx5 hm5 hxm)
    (abs_deriv_dividedCandidatePanel_le i hxc hx0)
    (abs_candidateVelocityCurvature_origin_le hm5)
    (abs_deriv_dividedCandidatePanel_sub_le i hxc hx0 ⟨hmc.1.le, hmc.2.le⟩ hm0)
  have hs : sharpSourceCheck k.val = true := by
    have h := RemainderBounds.remainder_checked k
    simp only [remainderCheck, Bool.and_eq_true] at h
    exact h.1
  have h₃ := abs_product_sub_le
    (abs_deriv_dividedCandidateVelocity_sub_le ⟨hx0, hx5.2⟩ ⟨hm0, hm5.2⟩ hxm)
    (abs_candidate_second_jet_le_of_checked k hs hxc)
    (abs_deriv_dividedCandidateVelocity_origin_le hm0 hm5.2)
    (abs_candidate_second_jet_sub_le i x m)
  have h₄ : |(candidateNormalization + dividedCandidateVelocity x) *
      (profilePanel GlobalReplay.candidateSlopes k).derivative.derivative.derivative.eval x -
      (candidateNormalization + dividedCandidateVelocity m) *
      (profilePanel GlobalReplay.candidateSlopes k).derivative.derivative.derivative.eval m| ≤
      (5 / 4) * δ * (1 / 7) := by
    rw [ThirdSource.third_jet_eval, ThirdSource.third_jet_eval, ← sub_mul,
      add_sub_add_left_eq_sub, abs_mul]
    exact mul_le_mul
      (abs_dividedCandidateVelocity_sub_le ⟨hx0, hx5.2⟩ ⟨hm0, hm5.2⟩)
      (abs_third_jet_le k (by dsimp only [k]; simp only [Fin.val_castAdd]; omega))
      (abs_nonneg _) (by dsimp only [δ]; positivity)
  rw [normalizedRegularResidualSecond_eq k hx, normalizedRegularResidualSecond_eq k hmc,
    ← candidateRegularThirdVelocity_eq, ← candidateRegularThirdVelocity_eq]
  have hsum (a b c d e f g h : ℝ) :
      |(a + b - c - d) - (e + f - g - h)| ≤
        |a - e| + |b - f| + |c - g| + |d - h| := by
    have he : (a + b - c - d) - (e + f - g - h) =
        (a - e) + (b - f) - (c - g) - (d - h) := by ring
    rw [he]
    exact (abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  apply (hsum _ _ _ _ _ _ _ _).trans
  dsimp only [δ, m, k] at h₁ h₂ h₃ h₄ hxm ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
