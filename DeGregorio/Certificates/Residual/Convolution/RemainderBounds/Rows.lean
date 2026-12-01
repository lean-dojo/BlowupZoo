/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderCheckBalls

/-!
# Ball tests of the residual remainder controls

`fastRowCheck b k` is the ball test of the panel `128 b + k` with its table entries read from slot
blocks selected once per block of panels (`rowCheck_of_fast`); panels beyond the mesh pass.
-/

@[expose] public section

open CAS.Numerics DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.RemainderBounds

/-- The ball test of the controls of panel `i` at precision `192`. -/
def rowCheck (i : ℕ) : Bool := remainderBallCheck 192 i

/-- The ball test of the controls of panel `128 b + k`, with the table entries read from the slot
blocks selected by the block `b`. -/
def fastRowCheck (b k : ℕ) : Bool :=
  !(Nat.blt (128 * b + k) 8000) ||
    remainderBallCheckOf 192 (128 * b + k) (Products.fastDirectEntries b k)
      (Products.fastReflectedEntries b k) (fastNodalEntries b k)
      (readLogPlus 104 LogTable.logDataBlocks b k) (readLogMinus 104 LogTable.logDataBlocks b k)

/-- For `k < 128` and `128 * b + k < 8000`, a true `fastRowCheck b k` proves
`rowCheck (128 * b + k)`. -/
theorem rowCheck_of_fast {b k : ℕ} (hk : k < 128) (hj : 128 * b + k < 8000)
    (h : fastRowCheck b k = true) : rowCheck (128 * b + k) = true := by
  rw [fastRowCheck, show Nat.blt (128 * b + k) 8000 = true from Nat.blt_eq.mpr hj,
    Bool.not_true, Bool.false_or, Products.fastDirectEntries_eq hk,
    Products.fastReflectedEntries_eq hk (by omega), fastNodalEntries_eq hk, readLogPlus_eq hk,
    readLogMinus_eq hk (by omega)] at h
  exact h

end DeGregorio.Certificates.Residual.Convolution.RemainderBounds
