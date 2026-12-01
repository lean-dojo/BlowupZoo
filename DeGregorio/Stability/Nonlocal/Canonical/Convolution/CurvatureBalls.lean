/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls

/-!
# Balls of the frozen velocity curvature

The ball mirror of `candidateCurvature` at precision `P`. The stored logarithms are exact on the
grid `2 ^ -96` (`storedLogBalls`), read from the slot blocks of the shared logarithm table
(`logEntryBalls`); the support slope jump multiplies their difference by the ball of the support
slope (`slopeJumpBalls`). Each mirror encloses the exact interval (`storedLogBalls_encloses`,
`slopeJumpBalls_encloses`, `candidateCurvatureBalls_encloses`). The variants ending in `Of` take
the table entries of the midpoint as arguments (`logPlusEntry`, `logMinusEntry`).
-/

@[expose] public section

open CAS.Numerics CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.GlobalReplay (slopePair pairValue_slopePair)

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The balls of `storedLogInterval value`, exact for `96 ≤ P`. -/
def storedLogBalls (P value : ℕ) : IntervalBalls :=
  ⟨(GridBall.ofFrac P false value (2 ^ 96)).sub (GridBall.ofNat P 8),
    (GridBall.ofFrac P false (value + 8) (2 ^ 96)).sub (GridBall.ofNat P 8)⟩

private theorem storedLogBalls_encloses (P value : ℕ) :
    (storedLogBalls P value).Encloses P (storedLogInterval value) := by
  have h8 := GridBall.ofNat_encloses P 8
  have hlo := GridBall.ofFrac_encloses_signedFrac P false value (2 ^ 96)
  have hhi := GridBall.ofFrac_encloses_signedFrac P false (value + 8) (2 ^ 96)
  simp only [signedFrac_false, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at hlo hhi h8
  exact ⟨GridBall.sub_encloses hlo h8, GridBall.sub_encloses hhi h8⟩

private theorem logData_lookup {i : ℕ} (hi : i < 16384) :
    LogTable.logData.lookup i = blockSlot 104 128 LogTable.logDataBlocks i := by
  unfold LogTable.logData
  rw [CoefficientTree.lookup_ofFnBlock _ _ _ (show i < 2 ^ 14 from hi), Nat.zero_add]

/-- The balls of entry `i` of the shared midpoint logarithm table. -/
def logEntryBalls (P i : ℕ) : IntervalBalls :=
  storedLogBalls P (blockSlot 104 128 LogTable.logDataBlocks i)

/-- `logEntryBalls P i.val` encloses entry `i` of the stored midpoint logarithm table. -/
theorem logEntryBalls_encloses (P : ℕ) (i : Fin 16000) :
    (logEntryBalls P i.val).Encloses P (storedMidpointLogTable LogTable.logData i) := by
  unfold logEntryBalls storedMidpointLogTable
  rw [← logData_lookup (by omega : i.val < 16384)]
  exact storedLogBalls_encloses P _

/-- For the last knot, the reflected midpoint logarithm index of `j` is `8000 + j`. -/
theorem midpointLogIndex_true_last (j : Fin 8000) :
    (midpointLogIndex true (Fin.last 8000) j).val = 8000 + j.val :=
  rfl

/-- For the last knot, the unreflected midpoint logarithm index of `j` is `7999 - j`. -/
theorem midpointLogIndex_false_last (j : Fin 8000) :
    (midpointLogIndex false (Fin.last 8000) j).val = 7999 - j.val := by
  have hj := j.isLt
  simp only [midpointLogIndex, Bool.false_eq_true, ↓reduceIte, Fin.val_last]
  split <;> omega

/-- The ball of the support slope `candidateSlopeQ (Fin.last 8000)`. -/
def endSlopeBall (P : ℕ) : GridBall :=
  pairFracBall P (slopePair 8000) GlobalReplay.denominator

/-- `endSlopeBall P` encloses the last candidate slope `candidateSlopeQ (Fin.last 8000)`. -/
theorem endSlopeBall_encloses (P : ℕ) :
    (endSlopeBall P).Encloses P (candidateSlopeQ (Fin.last 8000)) := by
  have h := pairFracBall_encloses P (slopePair 8000) GlobalReplay.denominator
  rw [pairValue_slopePair (by norm_num)] at h
  exact h

/-- The balls of the support slope jump from the two stored logarithm entries `lp` and `lm`. -/
def slopeJumpBallsOf (P lp lm : ℕ) : IntervalBalls :=
  IntervalBalls.mul P (pointBalls (endSlopeBall P))
    ((storedLogBalls P lp).sub (storedLogBalls P lm))

/-- The stored logarithm entry of the address `8000 + j`. -/
def logPlusEntry (j : ℕ) : ℕ := blockSlot 104 128 LogTable.logDataBlocks (8000 + j)

/-- The stored logarithm entry of the address `7999 - j`. -/
def logMinusEntry (j : ℕ) : ℕ := blockSlot 104 128 LogTable.logDataBlocks (7999 - j)

/-- The balls of the support slope jump `candidateMidpointSlopeJump` at the midpoint `j`. -/
def slopeJumpBalls (P j : ℕ) : IntervalBalls :=
  slopeJumpBallsOf P (logPlusEntry j) (logMinusEntry j)

private theorem slopeJumpBalls_encloses (P : ℕ) (j : Fin 8000) :
    (slopeJumpBalls P j.val).Encloses P
      (candidateMidpointSlopeJump (storedMidpointLogTable LogTable.logData) j) := by
  have ht := logEntryBalls_encloses P (midpointLogIndex true (Fin.last 8000) j)
  have hf := logEntryBalls_encloses P (midpointLogIndex false (Fin.last 8000) j)
  rw [midpointLogIndex_true_last] at ht
  rw [midpointLogIndex_false_last] at hf
  exact IntervalBalls.mul_encloses (pointBalls_encloses (endSlopeBall_encloses P))
    (IntervalBalls.sub_encloses ht hf)

/-- The balls of the candidate curvature from the product entries at the direct and the
reflected address and the two stored logarithm entries of the midpoint. -/
def candidateCurvatureBallsOf (P : ℕ) (D R : Products.ProductEntries) (lp lm : ℕ) :
    IntervalBalls :=
  IntervalBalls.divPositive P
    (((sourceSumBallsOf P 2 D).sub (sourceSumBallsOf P 2 R)).add (slopeJumpBallsOf P lp lm))
    (piBalls P)

/-- The balls of `candidateCurvature j`. -/
def candidateCurvatureBalls (P j : ℕ) : IntervalBalls :=
  candidateCurvatureBallsOf P (directEntries j) (reflectedEntries j) (logPlusEntry j)
    (logMinusEntry j)

/-- `candidateCurvatureBalls P j.val` encloses `candidateCurvature j`. -/
theorem candidateCurvatureBalls_encloses (P : ℕ) (j : Fin 8000) :
    (candidateCurvatureBalls P j.val).Encloses P (candidateCurvature j) :=
  IntervalBalls.divPositive_encloses
    (IntervalBalls.add_encloses
      (IntervalBalls.sub_encloses (sourceSumBalls_encloses P 2 false j)
        (sourceSumBalls_encloses P 2 true j)) (slopeJumpBalls_encloses P j))
    (piBalls_encloses P) piInterval_lo_pos

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
