/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows

/-!
# The data rows of the even interaction program

The data row `m` of the array `A` holds the wide rows of the nineteen stored even fields side by
side (`evenCat`), so its signed slot `150 j + l` is the slot `l` of the wide row of the field `j`
(`signedSlot_evenCat`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics

/-- The data row `m` of the array `A`: the wide rows of the nineteen stored even fields. -/
def evenCat (A m : ℕ) : ℕ := packSlots (127 * 150) 19 fun j ↦ wideRow j A m

/-- A data row equal to `evenCat` holds the wide rows of the fields in its signed slots. -/
theorem signedSlot_evenCat {A m : ℕ} (hrows : ∀ j < 19, wideRow j A m <
    2 ^ (127 * 150)) {j l : ℕ} (hj : j < 19) (hl : l < 150) :
    signedSlot 127 (150 * j + l) (evenCat A m) =
      signedSlot 127 l (wideRow j A m) := by
  unfold signedSlot evenCat
  rw [← slot_slot_mul hl, slot_packed_eq hrows, ite_eq_left hj]

/-- Concatenating 19 field rows of 150 signed 127-bit slots fits exactly 2850 slots when every input
row fits. -/
theorem evenCat_lt {A m : ℕ}
    (hrows : ∀ j < 19, wideRow j A m < 2 ^ (127 * 150)) :
    evenCat A m < 2 ^ (127 * (19 * 150)) := by
  unfold evenCat
  rw [show 127 * (19 * 150) = 127 * 150 * 19 by ring]
  exact packSlots_lt hrows

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
