/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public import DeGregorio.Certificates.Residual.Convolution.RemainderCheckBalls
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ValuesBalls

/-!
# Balls of the second residual derivative at the midpoints

The ball mirrors of `endpointEvenLogInterval`, `regularVelocityThirdInterval` and
`regularResidualSecondInterval` at precision `P`. The support constants are balls of natural
fractions: the endpoint second jet (`endpointSecondBall`) and the rational support term
`1 / (x + 10) - 1 / (x - 10) = 51200000 / (256000000 - (2 j + 1) ^ 2)` at the midpoint
`x = (2 j + 1) / 1600` (`supportRationalBall`). The variants ending in `Of` take the table
entries of the midpoint as arguments.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

/-- The ball of `candidateEndpointSecondQ`. -/
def endpointSecondBall (P : ℕ) : GridBall :=
  (jetValueBall P 2 7999).add ((jetValueBall P 3 7999).mulFrac 1 1600)

private theorem endpointSecondBall_encloses (P : ℕ) :
    (endpointSecondBall P).Encloses P candidateEndpointSecondQ := by
  have h := GridBall.add_encloses (jetValueBall_encloses_two P (Fin.last 7999))
    (GridBall.mulFrac_encloses (a := 1) (b := 1600)
      (jetValueBall_encloses_three P (Fin.last 7999)))
  simp only [Fin.val_last] at h
  unfold endpointSecondBall candidateEndpointSecondQ
  convert h using 1
  push_cast
  ring

/-- The balls of `endpointEvenLogInterval j` from the two stored logarithm entries. -/
def endpointEvenLogBallsOf (P lp lm : ℕ) : IntervalBalls :=
  (storedLogBalls P lm).add (storedLogBalls P lp)

/-- The balls of `endpointEvenLogInterval j`. -/
def endpointEvenLogBalls (P j : ℕ) : IntervalBalls :=
  endpointEvenLogBallsOf P (logPlusEntry j) (logMinusEntry j)

private theorem endpointEvenLogBalls_encloses (P : ℕ) (j : Fin 8000) :
    (endpointEvenLogBalls P j.val).Encloses P (endpointEvenLogInterval j) := by
  have ht := logEntryBalls_encloses P (midpointLogIndex true (Fin.last 8000) j)
  have hf := logEntryBalls_encloses P (midpointLogIndex false (Fin.last 8000) j)
  rw [midpointLogIndex_true_last] at ht
  rw [midpointLogIndex_false_last] at hf
  exact IntervalBalls.add_encloses hf ht

private theorem supportRational_midpoint (j : Fin 8000) :
    1 / (referenceMidpointQ j + 10) - 1 / (referenceMidpointQ j - 10) =
      ((51200000 : ℕ) : ℚ) / ((256000000 - (2 * j.val + 1) ^ 2 : ℕ) : ℚ) := by
  have hj := j.isLt
  have hsq : (2 * j.val + 1) ^ 2 < 256000000 := by nlinarith
  have hq : (j.val : ℚ) ≤ 7999 := by exact_mod_cast (show j.val ≤ 7999 by omega)
  have hq0 : (0 : ℚ) ≤ j.val := Nat.cast_nonneg _
  rw [Nat.cast_sub hsq.le]
  push_cast
  unfold referenceMidpointQ
  set x : ℚ := 2 * (j.val : ℚ) + 1 with hx
  have hp : x / 1600 + 10 = (x + 16000) / 1600 := by ring
  have hm : x / 1600 - 10 = (x - 16000) / 1600 := by ring
  have h1 : x + 16000 ≠ 0 := ne_of_gt (by linarith)
  have h2 : x - 16000 ≠ 0 := ne_of_lt (by linarith)
  have h3 : (256000000 : ℚ) - x ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  rw [hp, hm, one_div_div, one_div_div, div_sub_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring

/-- The ball of the rational support term at the midpoint `j`. -/
def supportRationalBall (P j : ℕ) : GridBall :=
  GridBall.ofFrac P false 51200000 (256000000 - (2 * j + 1) ^ 2)

private theorem supportRationalBall_encloses (P : ℕ) (j : Fin 8000) :
    (supportRationalBall P j.val).Encloses P
      (1 / (referenceMidpointQ j + 10) - 1 / (referenceMidpointQ j - 10)) := by
  rw [supportRational_midpoint]
  exact ofFrac_encloses_div P _ _

/-- The balls of the regular third velocity jet at the midpoint `j`, from the raw third-jet
product entries `td` and `tr` and the two stored logarithm entries. -/
def regularVelocityThirdBallsOf (P j td tr lp lm : ℕ) : IntervalBalls :=
  IntervalBalls.divPositive P
    ((((ThirdSource.sourceSumBallsOf P td).add (ThirdSource.sourceSumBallsOf P tr)).sub
        ((pointBalls (endpointSecondBall P)).mul P (endpointEvenLogBallsOf P lp lm))).add
      ((pointBalls (endSlopeBall P)).mul P (pointBalls (supportRationalBall P j))))
    (piBalls P)

/-- The balls of `regularVelocityThirdInterval j`. -/
def regularVelocityThirdBalls (P j : ℕ) : IntervalBalls :=
  regularVelocityThirdBallsOf P j (ThirdSource.productEntry false j)
    (ThirdSource.productEntry true j) (logPlusEntry j) (logMinusEntry j)

private theorem regularVelocityThirdBalls_encloses (P : ℕ) (j : Fin 8000) :
    (regularVelocityThirdBalls P j.val).Encloses P (regularVelocityThirdInterval j) :=
  IntervalBalls.divPositive_encloses
    (IntervalBalls.add_encloses
      (IntervalBalls.sub_encloses
        (IntervalBalls.add_encloses (ThirdSource.sourceSumBalls_encloses P false j)
          (ThirdSource.sourceSumBalls_encloses P true j))
        (IntervalBalls.mul_encloses (pointBalls_encloses (endpointSecondBall_encloses P))
          (endpointEvenLogBalls_encloses P j)))
      (IntervalBalls.mul_encloses (pointBalls_encloses (endSlopeBall_encloses P))
        (pointBalls_encloses (supportRationalBall_encloses P j))))
    (piBalls_encloses P) piInterval_lo_pos

/-- The balls of the regular second residual derivative at the midpoint `j`, from its table
entries. -/
def regularResidualSecondBallsOf (P j : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (td tr lp lm : ℕ) : IntervalBalls :=
  ((((regularVelocityThirdBallsOf P j td tr lp lm).mul P (pointBalls (jetValueBallOf P 0 N))).add
      ((candidateCurvatureBallsOf P D R lp lm).mul P (pointBalls (jetValueBallOf P 1 N)))).sub
      ((reactionBallsOf P D R).mul P (pointBalls (jetValueBallOf P 2 N)))).sub
    (midpointTransportThirdBallsOf P j D R N)

/-- The balls of `regularResidualSecondInterval j`. -/
def regularResidualSecondBalls (P j : ℕ) : IntervalBalls :=
  regularResidualSecondBallsOf P j (directEntries j) (reflectedEntries j) (nodalEntries j)
    (ThirdSource.productEntry false j) (ThirdSource.productEntry true j) (logPlusEntry j)
    (logMinusEntry j)

/-- `regularResidualSecondBalls P j.val` encloses `regularResidualSecondInterval j`. -/
theorem regularResidualSecondBalls_encloses (P : ℕ) (j : Fin 8000) :
    (regularResidualSecondBalls P j.val).Encloses P (regularResidualSecondInterval j) :=
  IntervalBalls.sub_encloses
    (IntervalBalls.sub_encloses
      (IntervalBalls.add_encloses
        (IntervalBalls.mul_encloses (regularVelocityThirdBalls_encloses P j)
          (pointBalls_encloses (jetValueBall_encloses_zero P j)))
        (IntervalBalls.mul_encloses (candidateCurvatureBalls_encloses P j)
          (pointBalls_encloses (jetValueBall_encloses_one P j))))
      (IntervalBalls.mul_encloses (reactionBalls_encloses P j)
        (pointBalls_encloses (jetValueBall_encloses_two P j))))
    (midpointTransportThirdBalls_encloses P j)

end DeGregorio.Certificates.Residual.Convolution
