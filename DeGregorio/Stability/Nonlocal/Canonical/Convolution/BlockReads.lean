/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import CAS.Numerics.PairChecks

/-!
# Reading slot tables block by block

A table stored in blocks of `128` slots is checked fastest block by block: entry `128 b + k`
is slot `k` of the literal `blocks b` (`blockSlot_eq_slot`), so a loop over the slots of one
block selects its literal once. `natAll_blocks_spec` turns a check over ranges of blocks
and their slots into a statement about every entry.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

open CAS.Numerics

/-- Entry `j` of the `128`-slot blocks is slot `j % 128` of block `j / 128`. -/
theorem blockSlot_eq_slot (w : ℕ) (blocks : ℕ → ℕ) {j b k : ℕ} (hb : j / 128 = b)
    (hk : j % 128 = k) : blockSlot w 128 blocks j = slot w k (blocks b) := by
  rw [← hb, ← hk]
  rfl

/-- A check over the slots of the blocks `start, …, start + count - 1` holds at every entry of
those blocks. -/
theorem natAll_blocks_spec {p : ℕ → ℕ → Bool} {start count : ℕ}
    (h : natAll count (fun b ↦ natAll 128 (fun k ↦ p (start + b) k)) = true) {i : ℕ}
    (hlo : 128 * start ≤ i) (hhi : i < 128 * (start + count)) :
    p (i / 128) (i % 128) = true :=
  natAll_spec (natAll_range_spec (p := fun b ↦ natAll 128 (fun k ↦ p b k)) h
    (by omega) (by omega)) (Nat.mod_lt _ (by norm_num))

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
