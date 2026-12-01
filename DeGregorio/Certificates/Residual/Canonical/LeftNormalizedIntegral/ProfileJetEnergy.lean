/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJets
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJets

/-!
# Integrated coefficient envelope for the origin panels

The reciprocal cubic coefficient controls the entire third divided profile jet
on a panel. Rounding the square envelope upward before summation keeps the
certificate an integer calculation, without multiplying unrelated rational
denominators. All coefficients come from the frozen candidate spline.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The panelwise bound for the third divided profile derivative. -/
def originThirdPanelBound (i : Fin 800) : ℚ :=
  6 * |candidatePanelCoefficients (i.castAdd 7200) 0 0| / ((i.val : ℚ) / 800) ^ 4

/-- Upward rounding of the regular curvature square envelope, at precision `10⁻⁶`. -/
def originRegularCurvatureEnergyRound (i : Fin 800) : ℕ :=
  ⌈1000000 * (1 + 3 * originThirdPanelBound i) ^ 2⌉₊

/-- A exactly checked integer sum bounds all 800 whole-panel coefficient envelopes. -/
private theorem sum_originRegularCurvatureEnergyRound_le :
    (∑ i : Fin 800, originRegularCurvatureEnergyRound i) ≤ 4000000000 := by
  cega [fast]

/-- The integrated rational envelope is at most five. -/
private theorem originRegularCurvatureEnergy_le :
    (1 / 800 : ℚ) * ∑ i : Fin 800, (1 + 3 * originThirdPanelBound i) ^ 2 ≤ 5 := by
  have h (i : Fin 800) :
      (1 + 3 * originThirdPanelBound i) ^ 2 ≤
        (originRegularCurvatureEnergyRound i : ℚ) / 1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 1000000)).mpr
    simpa only [originRegularCurvatureEnergyRound, mul_comm] using
      Nat.le_ceil (1000000 * (1 + 3 * originThirdPanelBound i) ^ 2)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)
  rw [← Finset.sum_div, ← Nat.cast_sum] at hs
  have hc : ((∑ i : Fin 800, originRegularCurvatureEnergyRound i) : ℚ) ≤ 4000000000 :=
    by exact_mod_cast sum_originRegularCurvatureEnergyRound_le
  push_cast at hs
  linarith

/-- The real coefficient envelope has the same certified integral bound. -/
theorem originRegularCurvatureEnergy_real_le :
    (1 / 800 : ℝ) * ∑ i : Fin 800, (1 + 3 * (originThirdPanelBound i : ℝ)) ^ 2 ≤ 5 := by
  have h := (Rat.cast_le (K := ℝ)).mpr originRegularCurvatureEnergy_le
  push_cast at h
  exact h

/-- Every coefficient bound is nonnegative, including the zero first coefficient. -/
theorem originThirdPanelBound_nonneg (i : Fin 800) :
    0 ≤ originThirdPanelBound i := by
  unfold originThirdPanelBound
  positivity

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
