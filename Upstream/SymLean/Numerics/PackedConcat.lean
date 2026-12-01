/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# Packed rows side by side

## Motivation

A certificate for several fields reads one long packed row that holds the rows of the fields one
after the other. Which slot of the long row is slot `l` of the row of the field `j`?

## The idea

`packSlots (w * L) F row` puts `F` rows of `L` slots of width `w` side by side. A slot of width
`w * L` holds `L` consecutive slots of width `w`, so slot `L j + l` of the long row is slot `l` of
`row j`, as long as every row fits its `L` slots.

## Main results

Both hold for all widths, all counts and all rows that fit (scope: all).

* `CAS.Numerics.signedSlot_packSlots_mul`: signed slot `L j + l` of the long row is signed slot
  `l` of `row j`.
* `CAS.Numerics.packSlots_mul_lt`: the long row fits `F L` slots of width `w`.

## Relations

They are `slot_slot_mul`, `slot_packed_eq` and `packSlots_lt` of `CAS/Numerics/PackedSlots.lean`.
The interaction certificates of the nonuniqueness proof of Hou, Wang and Yang prove this for 19
fields of 150 slots of 127 bits (`FiniteRank.EvenInteraction.signedSlot_evenCat` in BlowupZoo);
the certificate of (4.85) for the November data uses it for 18 fields of 186 bits.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- For `F` rows of `L` slots of width `w` packed side by side, signed slot `L j + l` of the
long row is signed slot `l` of the row `j`. -/
theorem signedSlot_packSlots_mul {w L F : ℕ} {row : ℕ → ℕ} (hrows : ∀ j < F, row j < 2 ^ (w * L))
    {j l : ℕ} (hj : j < F) (hl : l < L) :
    signedSlot w (L * j + l) (packSlots (w * L) F row) = signedSlot w l (row j) := by
  unfold signedSlot
  rw [← slot_slot_mul hl, slot_packed_eq hrows, ite_eq_left hj]

/-- `F` rows of `L` slots of width `w` packed side by side fit `F L` slots of width `w`. -/
theorem packSlots_mul_lt {w L F : ℕ} {row : ℕ → ℕ} (hrows : ∀ j < F, row j < 2 ^ (w * L)) :
    packSlots (w * L) F row < 2 ^ (w * (F * L)) := by
  rw [Nat.mul_comm F L, ← Nat.mul_assoc]
  exact packSlots_lt hrows

end CAS.Numerics
