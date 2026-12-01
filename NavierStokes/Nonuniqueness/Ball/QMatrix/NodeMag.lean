/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.QBudget
public import CAS.Numerics.PackedWindows

/-!
# Magnitude tables of widened node rows

A widened node row holds the values plus `2 ^ 61` in `210`-bit slots below `2 ^ 62`.
`nodeMagTable` collects, for every slot, the largest `|x - 2 ^ 61|` over a list of rows, and
`nodeMagCheck` checks one row against the table with two packed guard checks: after moving the
bias to `2 ^ 209`, `offsetBoundCheck` with the offsets `2 ^ 63 - 1 - M a` bounds every value by
`M a` (`abs_slot_sub_le_of_nodeMagCheck`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The slotwise maxima of `|x - 2 ^ 61|` over the rows `rows 0, …, rows (R - 1)`. -/
def nodeMagTable (n : ℕ) (rows : ℕ → ℕ) (R : ℕ) : ℕ :=
  let acc := (List.range R).foldl (fun acc r ↦
    let row := rows r
    acc.mapIdx fun a m ↦ max m (biasedAbs (2 ^ 61) (slot 210 a row))) (Array.replicate n 0)
  packSlots 64 n fun a ↦ acc.getD a 0

/-- The offsets `2 ^ 63 - 1 - M a` of the magnitude table `M`. -/
def nodeMagOff (n : ℕ) (M : ℕ → ℕ) : ℕ := packSlots 210 n fun a ↦ 2 ^ 63 - 1 - M a

/-- The check of a widened row against the offsets of a magnitude table. -/
def nodeMagCheck (n off row : ℕ) : Bool :=
  offsetBoundCheck 210 64 n off (Nat.add row (constSlots 210 n (2 ^ 209 - 2 ^ 61)))

/-- **Magnitudes from the check.** If every slot of a row of `n` slots lies below `2 ^ 62` and the
row passes `nodeMagCheck` against the offsets of `M`, every value is at most `M a`. -/
theorem abs_slot_sub_le_of_nodeMagCheck {n row : ℕ} {M : ℕ → ℕ}
    (hrow : ∀ a, slot 210 a row < 2 ^ 62) (hlt : row < 2 ^ (210 * n))
    (h : nodeMagCheck n (nodeMagOff n M) row = true) {a : ℕ} (ha : a < n) :
    |(slot 210 a row : ℤ) - 2 ^ 61| ≤ (M a : ℤ) := by
  have hb : slotBias 210 = 2 ^ 209 := by rw [show 210 = 209 + 1 by rfl, slotBias_succ]
  have hy : Nat.add row (constSlots 210 n (2 ^ 209 - 2 ^ 61)) =
      packSlots 210 n fun k ↦ slot 210 k row + (2 ^ 209 - 2 ^ 61) := by
    rw [Nat.add_eq, constSlots_eq (by norm_num), ← packSlots_slot hlt, packSlots_add,
      packSlots_slot hlt]
  have hfit : ∀ k < n, slot 210 k row + (2 ^ 209 - 2 ^ 61) < 2 ^ 210 := fun k _ ↦ by
    have := hrow k
    omega
  have hsig : ∀ k < n, signedSlot 210 k (Nat.add row (constSlots 210 n (2 ^ 209 - 2 ^ 61))) =
      (slot 210 k row : ℤ) - 2 ^ 61 := fun k hk ↦ by
    rw [hy, signedSlot, slot_packed_eq hfit, hb]
    simp only [hk, ↓reduceIte]
    push_cast [show (2 : ℕ) ^ 61 ≤ 2 ^ 209 by norm_num]
    ring
  have hoffslot : ∀ k < n, slot 210 k (nodeMagOff n M) = 2 ^ 63 - 1 - M k := fun k hk ↦ by
    unfold nodeMagOff
    rw [slot_packed_eq (fun j _ ↦ by omega)]
    simp only [hk, ↓reduceIte]
  have hoff : nodeMagOff n M < 2 ^ (210 * n) := packSlots_lt fun j _ ↦ by omega
  have hbound := abs_signedSlot_le_of_offsetBoundCheck (b := 2 ^ 61) (by norm_num) (by norm_num) h
    hoff (fun k hk ↦ by
      rw [hsig k hk]
      have := hrow k
      omega)
    (fun k hk ↦ by rw [hoffslot k hk, hb]; omega) ha
  rw [hsig a ha, hoffslot a ha] at hbound
  have hM : (((2 ^ 63 - 1 - M a : ℕ) : ℤ)) ≥ 2 ^ 63 - 1 - M a := by omega
  have : (2 : ℤ) ^ (64 - 1) - 1 - ((2 ^ 63 - 1 - M a : ℕ) : ℤ) ≤ M a := by
    norm_num
    omega
  linarith

end NavierStokes.Nonuniqueness.Ball
