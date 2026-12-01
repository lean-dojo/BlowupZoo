/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityQuotient
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityQuotient
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues

/-!
# The regular third velocity jet at the origin

The existing checked convolution encloses the regular third jet at the first
midpoint. Its proved origin modulus then bounds the value at zero, without
evaluating a singular logarithm or assuming a third derivative there.
-/

@[expose] public noncomputable section

open Set

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The convolution's regular jet is exactly the source and support expression used here. -/
theorem candidateRegularThirdVelocity_eq (x : ℝ) :
    candidateRegularThirdVelocity x = regularVelocityThird x := by
  unfold candidateRegularThirdVelocity candidateSupportThirdBoundary regularVelocityThird
  rw [candidateEndpointSecondQ_cast]
  have h (s a b c d p : ℝ) : (s + (-a * b + c * d)) / p =
      (s - a * b + c * d) / p := by cas
  exact h _ _ _ _ _ _

/-- The existing rational convolution enclosure puts the first midpoint jet in `[-1/3,1/3]`. -/
private theorem regular_third_first_midpoint_checked :
    -(1 / 3 : ℚ) ≤ (regularVelocityThirdInterval 0).lo ∧
      (regularVelocityThirdInterval 0).hi ≤ 1 / 3 := by
  cega [fast]

/-- The regular third jet at the first midpoint is at most `1/3` in absolute value. -/
private theorem abs_candidateRegularThirdVelocity_first_midpoint_le :
    |candidateRegularThirdVelocity (1 / 1600)| ≤ 1 / 3 := by
  have h := regularVelocityThirdInterval_sound 0
  have hl := (Rat.cast_le (K := ℝ)).mpr regular_third_first_midpoint_checked.1
  have hr := (Rat.cast_le (K := ℝ)).mpr regular_third_first_midpoint_checked.2
  norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hl hr
  rw [candidateRegularThirdVelocity_eq]
  have hm : (referenceMidpointQ 0 : ℝ) = 1 / 1600 := by norm_num [referenceMidpointQ]
  rw [hm] at h
  exact abs_le.mpr ⟨hl.trans h.1, h.2.trans hr⟩

/-- The regular third jet at zero has the unconditional bound `0.34`. -/
theorem abs_candidateRegularThirdVelocity_zero_le :
    |candidateRegularThirdVelocity 0| ≤ 17 / 50 := by
  have h := abs_candidateRegularThirdVelocity_sub_zero_le
    (by norm_num : (0 : ℝ) < 1 / 1600) (by norm_num)
  have hm := abs_candidateRegularThirdVelocity_first_midpoint_le
  have ht := abs_sub (candidateRegularThirdVelocity (1 / 1600))
    (candidateRegularThirdVelocity (1 / 1600) - candidateRegularThirdVelocity 0)
  rw [sub_sub_cancel] at ht
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
