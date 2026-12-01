/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntervals
public import DeGregorio.Certificates.Residual.Convolution.RemainderCheckBalls

/-!
# Balls of the quartic residual model

The ball mirrors of `modelCoefficientIntervals` and `modelRange` at precision `P`. The constant
factors `2`, `3`, `±1 / 2` and `-2` are scalings by natural fractions
(`modelCoefficient0BallsOf_encloses` to `modelCoefficient4BallsOf_encloses`,
`modelRangeBalls_encloses`). The variants ending in `Of` take the table entries of the panel as
arguments.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

private theorem constMulFrac_encloses_mul_const {P : ℕ} {S : IntervalBalls} {I : RationalInterval}
    (hS : S.Encloses P I) {neg : Bool} {a b : ℕ} {q : ℚ} (hq : q = signedFrac neg a b) :
    (IntervalBalls.constMulFrac neg a b S).Encloses P (I.mul (RationalInterval.const q)) := by
  rw [IntervalBalls.mul_const_eq]
  exact IntervalBalls.constMulFrac_encloses hS hq

/-- The balls of the model coefficient of degree `0` of the panel `i`, from its table entries. -/
def modelCoefficient0BallsOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) :
    IntervalBalls :=
  ((reactionBallsOf P D R).mul P (pointBalls (sourceCoefficientBallOf P 0 N))).sub
    ((transportBallsOf P i D R).mul P (pointBalls (sourceCoefficientBallOf P 1 N)))

/-- The balls of the model coefficient of degree `1` of the panel `i`, from its table entries. -/
def modelCoefficient1BallsOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm : ℕ) : IntervalBalls :=
  ((candidateCurvatureBallsOf P D R lp lm).mul P (pointBalls (sourceCoefficientBallOf P 0 N))).sub
    ((transportBallsOf P i D R).mul P
      (IntervalBalls.constMulFrac false 2 1 (pointBalls (sourceCoefficientBallOf P 2 N))))

/-- The balls of the model coefficient of degree `2` of the panel `i`, from its table entries. -/
def modelCoefficient2BallsOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm : ℕ) : IntervalBalls :=
  (((IntervalBalls.constMulFrac false 1 2 (candidateCurvatureBallsOf P D R lp lm)).mul P
        (pointBalls (sourceCoefficientBallOf P 1 N))).sub
      ((reactionBallsOf P D R).mul P (pointBalls (sourceCoefficientBallOf P 2 N)))).sub
    ((IntervalBalls.constMulFrac false 3 1 (transportBallsOf P i D R)).mul P
      (pointBalls (sourceCoefficientBallOf P 3 N)))

/-- The balls of the model coefficient of degree `3` of the panel `i`, from its table entries. -/
def modelCoefficient3BallsOf (P : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) :
    IntervalBalls :=
  (IntervalBalls.constMulFrac true 2 1 (reactionBallsOf P D R)).mul P
    (pointBalls (sourceCoefficientBallOf P 3 N))

/-- The balls of the model coefficient of degree `4` of the panel `i`, from its table entries. -/
def modelCoefficient4BallsOf (P : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm : ℕ) : IntervalBalls :=
  (IntervalBalls.constMulFrac true 1 2 (candidateCurvatureBallsOf P D R lp lm)).mul P
    (pointBalls (sourceCoefficientBallOf P 3 N))

private theorem modelCoefficientIntervals_zero (i : Fin 8000) :
    modelCoefficientIntervals i 0 =
      ((midpointReaction i).mul (RationalInterval.const (candidateCenteredCoefficients 0 i 0))).sub
        ((midpointTransport i).mul
          (RationalInterval.const (candidateCenteredCoefficients 0 i 1))) :=
  rfl

private theorem modelCoefficientIntervals_one (i : Fin 8000) :
    modelCoefficientIntervals i 1 =
      ((candidateCurvature i).mul
          (RationalInterval.const (candidateCenteredCoefficients 0 i 0))).sub
        ((midpointTransport i).mul ((RationalInterval.const 2).mul
          (RationalInterval.const (candidateCenteredCoefficients 0 i 2)))) :=
  rfl

private theorem modelCoefficientIntervals_two (i : Fin 8000) :
    modelCoefficientIntervals i 2 =
      ((((candidateCurvature i).mul (RationalInterval.const (1 / 2))).mul
            (RationalInterval.const (candidateCenteredCoefficients 0 i 1))).sub
          ((midpointReaction i).mul
            (RationalInterval.const (candidateCenteredCoefficients 0 i 2)))).sub
        (((RationalInterval.const 3).mul (midpointTransport i)).mul
          (RationalInterval.const (candidateCenteredCoefficients 0 i 3))) :=
  rfl

private theorem modelCoefficientIntervals_three (i : Fin 8000) :
    modelCoefficientIntervals i 3 =
      ((RationalInterval.const (-2)).mul (midpointReaction i)).mul
        (RationalInterval.const (candidateCenteredCoefficients 0 i 3)) :=
  rfl

private theorem modelCoefficientIntervals_four (i : Fin 8000) :
    modelCoefficientIntervals i 4 =
      ((candidateCurvature i).mul (RationalInterval.const (-1 / 2))).mul
        (RationalInterval.const (candidateCenteredCoefficients 0 i 3)) :=
  rfl

section Encloses

variable (P : ℕ) (i : Fin 8000)

private theorem modelCoefficient0BallsOf_encloses :
    (modelCoefficient0BallsOf P i.val (directEntries i.val) (reflectedEntries i.val)
      (nodalEntries i.val)).Encloses P (modelCoefficientIntervals i 0) := by
  rw [modelCoefficientIntervals_zero]
  exact IntervalBalls.sub_encloses
    (IntervalBalls.mul_encloses (reactionBalls_encloses P i)
      (pointBalls_encloses (sourceCoefficientBall_encloses P 0 i)))
    (IntervalBalls.mul_encloses (transportBalls_encloses P i)
      (pointBalls_encloses (sourceCoefficientBall_encloses P 1 i)))

private theorem modelCoefficient1BallsOf_encloses :
    (modelCoefficient1BallsOf P i.val (directEntries i.val) (reflectedEntries i.val)
      (nodalEntries i.val) (logPlusEntry i.val) (logMinusEntry i.val)).Encloses P
        (modelCoefficientIntervals i 1) := by
  rw [modelCoefficientIntervals_one]
  exact IntervalBalls.sub_encloses
    (IntervalBalls.mul_encloses (candidateCurvatureBalls_encloses P i)
      (pointBalls_encloses (sourceCoefficientBall_encloses P 0 i)))
    (IntervalBalls.mul_encloses (transportBalls_encloses P i)
      (IntervalBalls.constMulFrac_encloses
        (pointBalls_encloses (sourceCoefficientBall_encloses P 2 i))
        (by norm_num [signedFrac])))

private theorem modelCoefficient2BallsOf_encloses :
    (modelCoefficient2BallsOf P i.val (directEntries i.val) (reflectedEntries i.val)
      (nodalEntries i.val) (logPlusEntry i.val) (logMinusEntry i.val)).Encloses P
        (modelCoefficientIntervals i 2) := by
  rw [modelCoefficientIntervals_two]
  exact IntervalBalls.sub_encloses
    (IntervalBalls.sub_encloses
      (IntervalBalls.mul_encloses
        (constMulFrac_encloses_mul_const (candidateCurvatureBalls_encloses P i)
          (by norm_num [signedFrac]))
        (pointBalls_encloses (sourceCoefficientBall_encloses P 1 i)))
      (IntervalBalls.mul_encloses (reactionBalls_encloses P i)
        (pointBalls_encloses (sourceCoefficientBall_encloses P 2 i))))
    (IntervalBalls.mul_encloses
      (IntervalBalls.constMulFrac_encloses (transportBalls_encloses P i)
        (by norm_num [signedFrac]))
      (pointBalls_encloses (sourceCoefficientBall_encloses P 3 i)))

private theorem modelCoefficient3BallsOf_encloses :
    (modelCoefficient3BallsOf P (directEntries i.val) (reflectedEntries i.val)
      (nodalEntries i.val)).Encloses P (modelCoefficientIntervals i 3) := by
  rw [modelCoefficientIntervals_three]
  exact IntervalBalls.mul_encloses
    (IntervalBalls.constMulFrac_encloses (reactionBalls_encloses P i)
      (by norm_num [signedFrac]))
    (pointBalls_encloses (sourceCoefficientBall_encloses P 3 i))

private theorem modelCoefficient4BallsOf_encloses :
    (modelCoefficient4BallsOf P (directEntries i.val) (reflectedEntries i.val)
      (nodalEntries i.val) (logPlusEntry i.val) (logMinusEntry i.val)).Encloses P
        (modelCoefficientIntervals i 4) := by
  rw [modelCoefficientIntervals_four]
  exact IntervalBalls.mul_encloses
    (constMulFrac_encloses_mul_const (candidateCurvatureBalls_encloses P i)
      (by norm_num [signedFrac]))
    (pointBalls_encloses (sourceCoefficientBall_encloses P 3 i))

end Encloses

/-- The balls of the model range of the panel `i` over the displacement balls `S`, from the table
entries of the panel. -/
def modelRangeBallsOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) (lp lm : ℕ)
    (S : IntervalBalls) : IntervalBalls :=
  (modelCoefficient0BallsOf P i D R N).add (S.mul P
    ((modelCoefficient1BallsOf P i D R N lp lm).add (S.mul P
      ((modelCoefficient2BallsOf P i D R N lp lm).add (S.mul P
        ((modelCoefficient3BallsOf P D R N).add
          (S.mul P (modelCoefficient4BallsOf P D R N lp lm))))))))

/-- The balls of `modelRange i T` for balls `S` of the displacement interval `T`. -/
def modelRangeBalls (P i : ℕ) (S : IntervalBalls) : IntervalBalls :=
  modelRangeBallsOf P i (directEntries i) (reflectedEntries i) (nodalEntries i)
    (logPlusEntry i) (logMinusEntry i) S

/-- `modelRangeBalls P i.val S` encloses `modelRange i T` when `S` encloses `T`. -/
theorem modelRangeBalls_encloses {P : ℕ} (i : Fin 8000) {S : IntervalBalls}
    {T : RationalInterval} (hS : S.Encloses P T) :
    (modelRangeBalls P i.val S).Encloses P (modelRange i T) :=
  IntervalBalls.add_encloses (modelCoefficient0BallsOf_encloses P i)
    (IntervalBalls.mul_encloses hS (IntervalBalls.add_encloses
      (modelCoefficient1BallsOf_encloses P i) (IntervalBalls.mul_encloses hS
        (IntervalBalls.add_encloses (modelCoefficient2BallsOf_encloses P i)
          (IntervalBalls.mul_encloses hS (IntervalBalls.add_encloses
            (modelCoefficient3BallsOf_encloses P i)
            (IntervalBalls.mul_encloses hS (modelCoefficient4BallsOf_encloses P i))))))))

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
