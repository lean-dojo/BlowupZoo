/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.BlockReads

/-!
# Table entries of a block of midpoint rows

A certificate over the paper midpoints `j = 128 b + k` runs block by block: for a fixed block
index `b` the rows `k < 128` read their table entries from at most two slot blocks of each table,
selected once per block. The readers below take the entry at the address used by row `j` from
those two blocks, and each agrees with `blockSlot` at that address: `readSame` at `j`,
`readNext` at `j + 1`, `readDirect` at `15999 + j`, `readReflected` at `15998 - j`, `readLogPlus`
at `8000 + j` and `readLogMinus` at `7999 - j` (`readSame_eq` and its neighbours).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

open CAS.Numerics

/-- The entry `128 b + k` of a table in blocks of `128` slots of width `w`. -/
def readSame (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ := slot w k (blocks b)

/-- The entry `128 b + k + 1`. -/
def readNext (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.beq k 127) (slot w 0 (blocks (b + 1))) (slot w (k + 1) (blocks b))

/-- The entry `15999 + (128 b + k)`. -/
def readDirect (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.beq k 0) (slot w 127 (blocks (124 + b))) (slot w (k - 1) (blocks (125 + b)))

/-- The entry `15998 - (128 b + k)`. -/
def readReflected (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.beq k 127) (slot w 127 (blocks (123 - b))) (slot w (126 - k) (blocks (124 - b)))

/-- The entry `8000 + (128 b + k)`. -/
def readLogPlus (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.blt k 64) (slot w (64 + k) (blocks (62 + b))) (slot w (k - 64) (blocks (63 + b)))

/-- The entry `7999 - (128 b + k)`. -/
def readLogMinus (w : ℕ) (blocks : ℕ → ℕ) (b k : ℕ) : ℕ :=
  cond (Nat.blt k 64) (slot w (63 - k) (blocks (62 - b))) (slot w (191 - k) (blocks (61 - b)))

variable {w : ℕ} {blocks : ℕ → ℕ} {b k : ℕ}

/-- A reader `cond c x y` whose test `c` decides `p` is the entry `j` of the table when `x` is
that entry if `p` holds and `y` is that entry if `p` fails. -/
private theorem cond_eq_blockSlot {c : Bool} {p : Prop} (hc : c = true ↔ p) {x y j : ℕ}
    (htrue : p → blockSlot w 128 blocks j = x) (hfalse : ¬p → blockSlot w 128 blocks j = y) :
    cond c x y = blockSlot w 128 blocks j := by
  cases c
  · exact (hfalse fun hp ↦ absurd (hc.mpr hp) (by decide)).symm
  · exact (htrue (hc.mp rfl)).symm

/-- For `k < 128`, `readSame w blocks b k` is `blockSlot w 128 blocks (128 * b + k)`. -/
theorem readSame_eq (hk : k < 128) : readSame w blocks b k = blockSlot w 128 blocks (128 * b + k) :=
  (blockSlot_eq_slot w blocks (by omega) (by omega)).symm

/-- For `k < 128`, `readNext w blocks b k` is `blockSlot w 128 blocks (128 * b + k + 1)`. -/
theorem readNext_eq (hk : k < 128) :
    readNext w blocks b k = blockSlot w 128 blocks (128 * b + k + 1) :=
  cond_eq_blockSlot ⟨Nat.beq_eq.mp, Nat.beq_eq.mpr⟩
    (fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega))
    fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega)

/-- For `k < 128`, `readDirect w blocks b k` is
`blockSlot w 128 blocks (15999 + (128 * b + k))`. -/
theorem readDirect_eq (hk : k < 128) :
    readDirect w blocks b k = blockSlot w 128 blocks (15999 + (128 * b + k)) :=
  cond_eq_blockSlot ⟨Nat.beq_eq.mp, Nat.beq_eq.mpr⟩
    (fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega))
    fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega)

/-- For `k < 128` and `b ≤ 123`, `readReflected w blocks b k` is
`blockSlot w 128 blocks (15998 - (128 * b + k))`. -/
theorem readReflected_eq (hk : k < 128) (hb : b ≤ 123) :
    readReflected w blocks b k = blockSlot w 128 blocks (15998 - (128 * b + k)) :=
  cond_eq_blockSlot ⟨Nat.beq_eq.mp, Nat.beq_eq.mpr⟩
    (fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega))
    fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega)

/-- For `k < 128`, `readLogPlus w blocks b k` is
`blockSlot w 128 blocks (8000 + (128 * b + k))`. -/
theorem readLogPlus_eq (hk : k < 128) :
    readLogPlus w blocks b k = blockSlot w 128 blocks (8000 + (128 * b + k)) :=
  cond_eq_blockSlot ⟨Nat.blt_eq.mp, Nat.blt_eq.mpr⟩
    (fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega))
    fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega)

/-- For `k < 128` and `128 * b + k ≤ 7999`, `readLogMinus w blocks b k` is
`blockSlot w 128 blocks (7999 - (128 * b + k))`. -/
theorem readLogMinus_eq (hk : k < 128) (hj : 128 * b + k ≤ 7999) :
    readLogMinus w blocks b k = blockSlot w 128 blocks (7999 - (128 * b + k)) :=
  cond_eq_blockSlot ⟨Nat.blt_eq.mp, Nat.blt_eq.mpr⟩
    (fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega))
    fun h ↦ blockSlot_eq_slot w blocks (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
