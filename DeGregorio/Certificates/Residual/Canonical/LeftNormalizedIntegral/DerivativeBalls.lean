/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Derivative
public import DeGregorio.Certificates.Residual.Convolution.RemainderCheckBalls

/-!
# Balls of the differentiated origin-normalized residual

The ball mirror of `normalizedResidualDerivInterval` at precision `P`: the products by the
midpoint and by `2` are scalings by natural fractions, and the midpoint cube is the ball of the
fraction `(2 i + 1) ^ 3 / 1600 ^ 3` (`normalizedResidualDerivBalls_encloses`).
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

private theorem referenceMidpointQ_eq_signedFrac (i : Fin 8000) :
    referenceMidpointQ i = signedFrac false (2 * i.val + 1) 1600 := by
  simp only [signedFrac_false, referenceMidpointQ]
  push_cast
  ring

/-- The ball of the cube of the midpoint `referenceMidpointQ i`. -/
def midpointCubeBall (P i : ℕ) : GridBall :=
  GridBall.ofFrac P false ((2 * i + 1) ^ 3) 4096000000

private theorem midpointCubeBall_encloses (P : ℕ) (i : Fin 8000) :
    (midpointCubeBall P i.val).Encloses P (referenceMidpointQ i ^ 3) := by
  have h := ofFrac_encloses_div P ((2 * i.val + 1) ^ 3) 4096000000
  rwa [show (((2 * i.val + 1) ^ 3 : ℕ) : ℚ) / ((4096000000 : ℕ) : ℚ) = referenceMidpointQ i ^ 3 by
    simp only [referenceMidpointQ]
    push_cast
    ring] at h

/-- The balls of `normalizedResidualDerivInterval i`. -/
def normalizedResidualDerivBalls (P i : ℕ) : IntervalBalls :=
  IntervalBalls.divPositive P
    ((IntervalBalls.constMulFrac false (2 * i + 1) 1600 (midpointResidualDerivBalls P i)).sub
      (IntervalBalls.constMulFrac false 2 1 (residualBalls P i)))
    (pointBalls (midpointCubeBall P i))

/-- `normalizedResidualDerivBalls P i.val` encloses `normalizedResidualDerivInterval i`. -/
theorem normalizedResidualDerivBalls_encloses (P : ℕ) (i : Fin 8000) :
    (normalizedResidualDerivBalls P i.val).Encloses P (normalizedResidualDerivInterval i) :=
  IntervalBalls.divPositive_encloses
    (IntervalBalls.sub_encloses
      (IntervalBalls.constMulFrac_encloses (midpointResidualDerivBalls_encloses P i)
        (referenceMidpointQ_eq_signedFrac i))
      (IntervalBalls.constMulFrac_encloses (residualBalls_encloses P i)
        (by norm_num [signedFrac])))
    (pointBalls_encloses (midpointCubeBall_encloses P i)) _

end DeGregorio.Certificates.Residual.Convolution
