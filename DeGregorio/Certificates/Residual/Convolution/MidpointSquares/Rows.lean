/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Certificates.Residual.Convolution.MidpointCheckBalls
public meta import CAS.Numerics.Json

/-!
# The stored midpoint square bounds and their ball tests

`fastRowCheck b k` is the ball test of the row `128 b + k` with its table entries read from slot
blocks selected once per block of rows (`rowCheck_of_fast`).
-/

@[expose] public section

open CAS.Numerics DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.MidpointSquares

/-- The 8000 midpoint bounds and 192 zero padding rows,
in blocks of 128 slots of 72 bits. -/
def dataBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 72 128 (include_str "candidates.json") "values" 8192

/-- The ball test of row `i` at precision `192`, against its stored bound. -/
def rowCheck (i : ℕ) : Bool := squareBallCheck 192 i (blockSlot 72 128 dataBlocks i)

/-- The ball test of row `128 b + k`, with the table entries read from the slot blocks selected by
the block `b`. -/
def fastRowCheck (b k : ℕ) : Bool :=
  squareBallCheckOf 192 (128 * b + k) (Products.fastDirectEntries b k)
    (Products.fastReflectedEntries b k) (fastNodalEntries b k) (readSame 72 dataBlocks b k)

/-- For `k < 128` and `b ≤ 123`, a true `fastRowCheck b k` proves `rowCheck (128 * b + k)`. -/
theorem rowCheck_of_fast {b k : ℕ} (hk : k < 128) (hb : b ≤ 123)
    (h : fastRowCheck b k = true) : rowCheck (128 * b + k) = true := by
  rw [fastRowCheck, Products.fastDirectEntries_eq hk, Products.fastReflectedEntries_eq hk hb,
    fastNodalEntries_eq hk, readSame_eq hk] at h
  exact h

end DeGregorio.Certificates.Residual.Convolution.MidpointSquares
