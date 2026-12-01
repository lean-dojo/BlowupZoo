/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeCheck
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValuesBalls

/-!
# Ball tests of the second derivative square rows

The ball mirror of `normalizedRegularResidualSecondInterval` at precision `P`, and
`secondSquareBallCheck P i upper`, which decides `secondResidualSquareCheck i upper` from the
balls (`secondResidualSquareCheck_of_ball`).
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

private theorem one_div_midpoint (i : Fin 8000) :
    1 / referenceMidpointQ i = signedFrac false 1600 (2 * i.val + 1) := by
  simp only [signedFrac_false, referenceMidpointQ, one_div_div]
  push_cast
  ring

private theorem one_div_midpoint_sq (i : Fin 8000) :
    1 / referenceMidpointQ i ^ 2 = signedFrac false 2560000 ((2 * i.val + 1) ^ 2) := by
  simp only [signedFrac_false, referenceMidpointQ, div_pow, one_div_div]
  push_cast
  ring

/-- The balls of the normalized regular second residual derivative at the midpoint `i`, from its
table entries. -/
def normalizedRegularResidualSecondBallsOf (P i : ℕ) (D R : Products.ProductEntries)
    (N : NodalEntries) (td tr lp lm : ℕ) : IntervalBalls :=
  (IntervalBalls.constMulFrac false 1600 (2 * i + 1)
      (regularResidualSecondBallsOf P i D R N td tr lp lm)).sub
    (IntervalBalls.constMulFrac false 2560000 ((2 * i + 1) ^ 2)
      (midpointResidualDerivBallsOf P i D R N lp lm))

/-- The balls of `normalizedRegularResidualSecondInterval i`. -/
def normalizedRegularResidualSecondBalls (P i : ℕ) : IntervalBalls :=
  normalizedRegularResidualSecondBallsOf P i (directEntries i) (reflectedEntries i)
    (nodalEntries i) (ThirdSource.productEntry false i) (ThirdSource.productEntry true i)
    (logPlusEntry i) (logMinusEntry i)

private theorem normalizedRegularResidualSecondBalls_encloses (P : ℕ) (i : Fin 8000) :
    (normalizedRegularResidualSecondBalls P i.val).Encloses P
      (normalizedRegularResidualSecondInterval i) := by
  unfold normalizedRegularResidualSecondBalls normalizedRegularResidualSecondBallsOf
    normalizedRegularResidualSecondInterval
  rw [IntervalBalls.mul_const_eq, IntervalBalls.mul_const_eq]
  exact IntervalBalls.sub_encloses
    (IntervalBalls.constMulFrac_encloses (regularResidualSecondBalls_encloses P i)
      (one_div_midpoint i))
    (IntervalBalls.constMulFrac_encloses (midpointResidualDerivBalls_encloses P i)
      (one_div_midpoint_sq i))

/-- The ball test of the row `i` of the second derivative square table at precision `P`, from the
table entries of the midpoint. -/
def secondSquareBallCheckOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (td tr lp lm upper : ℕ) : Bool :=
  !(Nat.blt i 8000) ||
    (GridBall.leCertain ((regularResidualSecondBallsOf P i D R N td tr lp lm).powNat P 2).hi
        (GridBall.ofFrac P false (upper % secondSquareRadix) squareDenominator) &&
      (!(Nat.blt i 4000) ||
        GridBall.leCertain
          ((normalizedRegularResidualSecondBallsOf P i D R N td tr lp lm).powNat P 2).hi
          (GridBall.ofFrac P false (upper / secondSquareRadix) squareDenominator)))

/-- The ball test of the row `i` of the second derivative square table at precision `P`. -/
def secondSquareBallCheck (P i upper : ℕ) : Bool :=
  secondSquareBallCheckOf P i (directEntries i) (reflectedEntries i) (nodalEntries i)
    (ThirdSource.productEntry false i) (ThirdSource.productEntry true i) (logPlusEntry i)
    (logMinusEntry i) upper

/-- A true ball test `secondSquareBallCheck P i upper` proves
`secondResidualSquareCheck i upper`. -/
theorem secondResidualSquareCheck_of_ball {P i upper : ℕ}
    (h : secondSquareBallCheck P i upper = true) : secondResidualSquareCheck i upper = true := by
  unfold secondResidualSquareCheck
  split_ifs with hi
  · simp only [secondSquareBallCheck, secondSquareBallCheckOf,
      show Nat.blt i 8000 = true from Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine decide_eq_true ⟨GridBall.le_of_leCertain
      (IntervalBalls.powNat_encloses (regularResidualSecondBalls_encloses P ⟨i, hi⟩) 2).2
      (ofFrac_encloses_div P _ squareDenominator) h.1, fun h4 ↦ ?_⟩
    rcases h.2 with h5 | h5
    · exact absurd (Nat.blt_eq.mpr h4) (by simp [h5])
    · exact GridBall.le_of_leCertain
        (IntervalBalls.powNat_encloses
          (normalizedRegularResidualSecondBalls_encloses P ⟨i, hi⟩) 2).2
        (ofFrac_encloses_div P _ squareDenominator) h5
  · rfl

end DeGregorio.Certificates.Residual.Convolution
