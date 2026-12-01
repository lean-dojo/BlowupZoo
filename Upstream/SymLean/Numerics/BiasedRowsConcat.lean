/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSignedRows
import Mathlib.Tactic.Ring

/-!
# Signed packed rows side by side in their biased form

## Motivation

A kernel check compares several signed packed rows with one stored number. Each row
`x j = ∑_q c q 2^(W q)` of `n` slots goes, as the natural number `x j + zBias W n`, into the
slot `j` of width `W n` of one long number, and a consumer of the stored number reads the slot
`m` and subtracts the bias. Is the integer that it gets the row `x m`?

## The idea

For entries that fit their slots the biased form `x + zBias W n` of a row is the packing of
the natural numbers `c q + 2^(W-1)`, each below `2^W` (`zPack_add_zBias`, `toNat_slots_lt`).
So it is a natural number below `2^(W n)`: going to the natural numbers and back loses
nothing, and the number fills one slot of width `W n`. `slot_packed_eq` reads a slot of a
packing of numbers that fit.

## Main results

All for every positive width `W`, every number `n` of slots and all entries with `ZFits W n c`
(scope: all).

* `toNat_zPack_add_zBias_lt`: the biased form `(zPack W n c + zBias W n).toNat` of a row is
  below `2^(W n)`.
* `toNat_zPack_add_zBias_sub_zBias`: the biased form of a row less the bias is the row.
* `slot_packSlots_toNat_add_zBias_sub_zBias` (every number `F` of rows, all integers `x j`,
  `j < F`, that are such rows): the slot `m < F` of width `W n` of the packing of the biased
  forms, less the bias, is `x m`.

## Relations

`zPack`, `zBias`, `ZFits`, `zPack_add_zBias`, `zPack_biased_toNat`, `toNat_slots_lt`
(`CAS/Numerics/PackedSignedRows.lean`); `packSlots_lt`, `slot_packed_eq`
(`CAS/Numerics/PackedSlots.lean`). `signedSlot_packSlots_mul` (`PackedConcat.lean`) reads a
signed slot of natural rows side by side, and `zSum_zUp_zPack` (`PackedBlocks.lean`) puts signed
rows side by side with no bias. BlowupZoo writes `zOfBiased W n x` for `x` less the bias
(`NavierStokes/Nonuniqueness/Exact/Transport/RowPrograms.lean`) and decodes any number below
`2^(W n)` slot by slot (`zOfBiased_eq_zPack`); here the number is the biased form of a given
row and the row comes back whole. The first user is the check of the table rows of five
residual columns against one stored number
(`NavierStokes/Nonuniqueness/ExactCert/OddBall/GroupSound.lean`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The biased form of a signed row fits its slots.** For `0 < W` and entries with
`ZFits W n c`: the natural number `(zPack W n c + zBias W n).toNat` is below `2^(W n)`. It is
the packing of the numbers `c q + 2^(W-1)`, each below `2^W`. -/
theorem toNat_zPack_add_zBias_lt {W n : ℕ} (hW : 0 < W) {c : ℕ → ℤ} (h : ZFits W n c) :
    Int.toNat (Int.add (zPack W n c) (zBias W n)) < 2 ^ (W * n) := by
  rw [zPack_biased_toNat hW h]
  exact packSlots_lt (toNat_slots_lt hW h)

/-- **A signed row comes back from its biased form.** For `0 < W` and entries with
`ZFits W n c`: the natural number `(zPack W n c + zBias W n).toNat`, as an integer, less the
bias `zBias W n` is `zPack W n c`. The biased row is not negative, since it is a packing of
natural numbers. -/
theorem toNat_zPack_add_zBias_sub_zBias {W n : ℕ} (hW : 0 < W) {c : ℕ → ℤ}
    (h : ZFits W n c) :
    Int.sub (Int.ofNat (Int.toNat (Int.add (zPack W n c) (zBias W n)))) (zBias W n) =
      zPack W n c := by
  have h0 : 0 ≤ zPack W n c + zBias W n := by
    rw [zPack_add_zBias hW h]
    exact Int.natCast_nonneg _
  change ((zPack W n c + zBias W n).toNat : ℤ) - zBias W n = zPack W n c
  rw [Int.toNat_of_nonneg h0]
  ring

/-- **Signed rows side by side in their biased form.** Let `0 < W` and let every integer
`x j`, `j < F`, be a packed row `zPack W n c` of entries with `ZFits W n c`. In the packing of
the natural numbers `(x j + zBias W n).toNat` in slots of width `W n`, the slot `m < F`, as an
integer, less the bias `zBias W n` is `x m`. -/
theorem slot_packSlots_toNat_add_zBias_sub_zBias {W n F : ℕ} (hW : 0 < W) {x : ℕ → ℤ}
    (hx : ∀ j < F, ∃ c, x j = zPack W n c ∧ ZFits W n c) {m : ℕ} (hm : m < F) :
    Int.sub (Int.ofNat (slot (W * n) m
      (packSlots (W * n) F fun j ↦ Int.toNat (Int.add (x j) (zBias W n))))) (zBias W n) =
      x m := by
  have hlt : ∀ j < F, Int.toNat (Int.add (x j) (zBias W n)) < 2 ^ (W * n) := fun j hj ↦ by
    obtain ⟨c, hc, hfit⟩ := hx j hj
    rw [hc]
    exact toNat_zPack_add_zBias_lt hW hfit
  obtain ⟨c, hc, hfit⟩ := hx m hm
  rw [slot_packed_eq hlt, ite_eq_left hm, hc]
  exact toNat_zPack_add_zBias_sub_zBias hW hfit

end CAS.Numerics
