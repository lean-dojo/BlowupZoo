/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# Packed rows of biased natural numbers

## Motivation

A stored table holds small natural numbers, or words that carry a small bias, in the signed
slots of a packed row. Which integer does a signed slot of such a row hold, and does the row fit
its slots?

## The idea

A signed slot of width `w + 1` holds its value plus the bias `2^w`. A natural number below `2^w`
plus the bias is below `2^(w+1)`, so it fits the slot and the signed slot gives the number back.
A word below `2^(w₀+1)` that carries the bias `2^w₀` fits a wider slot once the difference of the
two biases is added, and the signed slot of the wider row is the word minus its own bias.

## Main results

All hold for all widths, all counts and all rows (scope: all).

* `CAS.Numerics.add_slotBias_lt`, `CAS.Numerics.packSlots_add_slotBias_lt`,
  `CAS.Numerics.signedSlot_packSlots_add_slotBias`: rows of natural numbers below `2^w`.
* `CAS.Numerics.rebias_lt`, `CAS.Numerics.packSlots_rebias_lt`,
  `CAS.Numerics.signedSlot_packSlots_rebias`: rows of biased words moved to wider slots.

## Relations

They are `slot_packed_eq`, `packSlots_lt` and `slotBias_succ` of `CAS/Numerics/PackedSlots.lean`.
The residual certificate of the nonuniqueness proof of Hou, Wang and Yang proves them for slots
of 240 and 840 bits and for 64-bit words in slots of 352 bits
(`NavierStokes.SpectralProfile.signedSlot_swirlQuotientRow150`,
`signedSlot_conversionLiteral150` and `signedSlot_thetaCosRow` in BlowupZoo). `biasedPack` packs
integers and clamps them; these lemmas are for rows written with natural-number operations only,
which a kernel check compares with a stored literal.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- A natural number below `2^w` plus the bias of a slot of width `w + 1` fits the slot. -/
theorem add_slotBias_lt {w x : ℕ} (hx : x < 2 ^ w) : x + slotBias (w + 1) < 2 ^ (w + 1) := by
  rw [slotBias_succ, Nat.pow_succ, Nat.mul_two]
  exact Nat.add_lt_add_right hx _

/-- A packed row of `n` natural numbers below `2^w`, each plus the bias, fits `n` slots of width
`w + 1`. -/
theorem packSlots_add_slotBias_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w) :
    packSlots (w + 1) n (fun k ↦ f k + slotBias (w + 1)) < 2 ^ ((w + 1) * n) :=
  packSlots_lt fun k hk ↦ add_slotBias_lt (hf k hk)

/-- Signed slot `k < n` of a packed row of natural numbers below `2^w`, each plus the bias, is
the number `f k`. -/
theorem signedSlot_packSlots_add_slotBias {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w)
    {k : ℕ} (hk : k < n) :
    signedSlot (w + 1) k (packSlots (w + 1) n fun k ↦ f k + slotBias (w + 1)) = f k := by
  rw [signedSlot, slot_packed_eq (fun i hi ↦ add_slotBias_lt (hf i hi)) k, ite_eq_left hk]
  omega

/-- A word below `2^(w₀+1)` plus the difference of the biases of the widths `w + 1` and `w₀ + 1`
fits a slot of width `w + 1`, when `w₀ ≤ w`. -/
theorem rebias_lt {w₀ w x : ℕ} (hw : w₀ ≤ w) (hx : x < 2 ^ (w₀ + 1)) :
    x + (slotBias (w + 1) - slotBias (w₀ + 1)) < 2 ^ (w + 1) := by
  have h1 : (2 : ℕ) ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [slotBias_succ, slotBias_succ, Nat.pow_succ, Nat.mul_two]
  rw [Nat.pow_succ, Nat.mul_two] at hx
  omega

/-- A packed row of `n` words below `2^(w₀+1)`, each moved from the bias of width `w₀ + 1` to
the bias of width `w + 1`, fits `n` slots of width `w + 1`, when `w₀ ≤ w`. -/
theorem packSlots_rebias_lt {w₀ w n : ℕ} (hw : w₀ ≤ w) {f : ℕ → ℕ}
    (hf : ∀ k < n, f k < 2 ^ (w₀ + 1)) :
    packSlots (w + 1) n (fun k ↦ f k + (slotBias (w + 1) - slotBias (w₀ + 1))) <
      2 ^ ((w + 1) * n) :=
  packSlots_lt fun k hk ↦ rebias_lt hw (hf k hk)

/-- Signed slot `k < n` of a packed row of words below `2^(w₀+1)`, each moved from the bias of
width `w₀ + 1` to the bias of width `w + 1`, is the word minus the bias of width `w₀ + 1`: the
wider row holds the same signed values. -/
theorem signedSlot_packSlots_rebias {w₀ w n : ℕ} (hw : w₀ ≤ w) {f : ℕ → ℕ}
    (hf : ∀ k < n, f k < 2 ^ (w₀ + 1)) {k : ℕ} (hk : k < n) :
    signedSlot (w + 1) k
        (packSlots (w + 1) n fun k ↦ f k + (slotBias (w + 1) - slotBias (w₀ + 1))) =
      (f k : ℤ) - slotBias (w₀ + 1) := by
  have h1 : slotBias (w₀ + 1) ≤ slotBias (w + 1) := slotBias_le_slotBias (by omega)
  rw [signedSlot, slot_packed_eq (fun i hi ↦ rebias_lt hw (hf i hi)) k, ite_eq_left hk]
  omega

end CAS.Numerics
