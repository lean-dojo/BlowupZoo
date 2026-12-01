/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheckBalls
public meta import CAS.Numerics.Json

/-!
# The stored derivative square bounds and their ball tests

`fastRowCheck b k` is the ball test of the row `128 b + k` with its table entries read from slot
blocks selected once per block of rows (`rowCheck_of_fast`).
-/

@[expose] public section

open CAS.Numerics DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.DerivativeSquares

/-- All 8000 derivative-square rows, followed by 192 zero padding entries,
in blocks of 128 slots of 88 bits. -/
def dataBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 88 128 (include_str "candidates.json") "values" 8192

/-- The ball test of row `i` at precision `192`, against its stored bound. -/
def rowCheck (i : ℕ) : Bool := derivativeSquareBallCheck 192 i (blockSlot 88 128 dataBlocks i)

/-- The ball test of row `128 b + k`, with the table entries read from the slot blocks selected by
the block `b`. -/
def fastRowCheck (b k : ℕ) : Bool :=
  derivativeSquareBallCheckOf 192 (128 * b + k) (Products.fastDirectEntries b k)
    (Products.fastReflectedEntries b k) (fastNodalEntries b k)
    (readLogPlus 104 LogTable.logDataBlocks b k) (readLogMinus 104 LogTable.logDataBlocks b k)
    (readSame 88 dataBlocks b k)

/-- For `k < 128` and `b ≤ 123`, a true `fastRowCheck b k` proves `rowCheck (128 * b + k)`. -/
theorem rowCheck_of_fast {b k : ℕ} (hk : k < 128) (hb : b ≤ 123)
    (h : fastRowCheck b k = true) : rowCheck (128 * b + k) = true := by
  by_cases hj : 128 * b + k < 8000
  · rw [fastRowCheck, Products.fastDirectEntries_eq hk, Products.fastReflectedEntries_eq hk hb,
      fastNodalEntries_eq hk, readLogPlus_eq hk, readLogMinus_eq hk (by omega),
      readSame_eq hk] at h
    exact h
  · simp only [rowCheck, derivativeSquareBallCheck, derivativeSquareBallCheckOf,
      show Nat.blt (128 * b + k) 8000 = false from
        Bool.eq_false_iff.mpr fun e ↦ hj (Nat.blt_eq.mp e), Bool.not_false, Bool.true_or]

end DeGregorio.Certificates.Residual.Convolution.DerivativeSquares
