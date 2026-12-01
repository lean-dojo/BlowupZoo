/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows
public import Upstream.SymLean.Numerics.PackedConcat

/-!
# The data rows of the interaction program of the November even inverse fields

## Motivation

The program of (4.85) works on all 18 fields at once. In which form does it read their
coefficients?

## The idea

For each radial mode `m` and each of the three arrays, the wide rows of the 18 fields are put
side by side in one packed number, `cat A m`. Slot `150 j + l` of it is slot `l` of the row of
the field `j`, so one multiplication of this number by a word of the `β` rule acts on all fields.

## Main results

* `cat` (one example, the November data): the data row `m` of the array `A`.
* `signedSlot_cat`, `cat_lt`: its slots are those of the wide rows, and it fits `18 · 150` slots.

## Relations

Both facts are `CAS.Numerics.signedSlot_packSlots_mul` and `packSlots_mul_lt` (`Upstream/`).
Level 8 has `FiniteRank.EvenInteraction.evenCat` for its own 19 fields. `Kernel.lean` stores the
rows as literals.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics

/-- The data row `m` of the array `A`: the wide rows of the 18 fields side by side. -/
def cat (A m : ℕ) : ℕ := packSlots (186 * 150) 18 fun j ↦ wideRow j A m

/-- A data row holds the wide rows of the fields in its signed slots. -/
theorem signedSlot_cat {A m : ℕ} (hrows : ∀ j < 18, wideRow j A m < 2 ^ (186 * 150)) {j l : ℕ}
    (hj : j < 18) (hl : l < 150) :
    signedSlot 186 (150 * j + l) (cat A m) = signedSlot 186 l (wideRow j A m) :=
  signedSlot_packSlots_mul hrows hj hl

/-- A data row fits `18 · 150` slots of 186 bits when every wide row fits its 150 slots. -/
theorem cat_lt {A m : ℕ} (hrows : ∀ j < 18, wideRow j A m < 2 ^ (186 * 150)) :
    cat A m < 2 ^ (186 * (18 * 150)) :=
  packSlots_mul_lt hrows

end NavierStokes.Nonuniqueness.Exact.Interaction
