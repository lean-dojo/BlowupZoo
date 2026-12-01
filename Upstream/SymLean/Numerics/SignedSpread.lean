/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSignedRows
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Spreading a signed packed row to wider slots

## Motivation

A certificate forms a row of signed integers in narrow slots and then multiplies rows, which
needs slots wide enough for the entries of the products. Can a signed row of `n` slots of width
`w` be moved to slots of width `W ≥ w` with a number of big-number operations that grows like
the logarithm of `n`, and is the result the same row?

## The idea

The signed row `zPack w n c` plus the bias row is a natural number whose slots are the biased
entries `c q + 2 ^ (w - 1)`, all below `2 ^ w` when the entries fit. `spread` moves the slots of
such a number to the width `W` in `p` steps, for `2 ^ p` slots; a row of `n ≤ 2 ^ p` slots is a
row of `2 ^ p` slots whose last slots are zero. Subtracting the bias `2 ^ (w - 1)` in every wide
slot gives back the signed entries.

## Main results

* `zSpread` (all widths, all rows): the operation.
* `zSpread_zPack` (all `0 < w ≤ W`, all `n ≤ 2 ^ p`, all entries that fit the slots of width
  `w`): `zSpread w W p n (zPack w n c) = zPack W n c`.

## Relations

`spread`, `spread_packSlots` ([PackedSpreadSteps](PackedSpreadSteps.lean)); `zPack`, `ZFits`,
`zBias`, `zPack_biased_toNat`, `toNat_slots_lt`, `zPack_add_const`
([PackedSignedRows](PackedSignedRows.lean)); `packSlots_of_zero`, `constSlots`
([PackedSlots](PackedSlots.lean)); `packSlots_congr` ([PackedWindows](PackedWindows.lean)).
`spreadSlots_biased` of [PackedSignedRows](PackedSignedRows.lean) spreads to a stride `S` slot
by slot. The first user is the row program of the operator part of (4.77) of the nonuniqueness
proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/OperatorRowPrograms.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- A signed row of `n` slots of width `w` spread to slots of width `W`, with `p` spreading
steps (`n ≤ 2 ^ p`). -/
def zSpread (w W p n : ℕ) (x : ℤ) : ℤ :=
  Int.sub (Int.ofNat (spread w W p (Int.toNat (Int.add x (zBias w n)))))
    (Int.ofNat (constSlots W n (Nat.pow 2 (Nat.sub w 1))))

/-- **Spreading a signed row.** For `0 < w ≤ W`, `n ≤ 2 ^ p` and entries that fit the slots of
width `w`, `zSpread w W p n` takes the row of the entries in slots of width `w` to the row of
the same entries in slots of width `W`. -/
theorem zSpread_zPack {w W p n : ℕ} (hw : 0 < w) (hW : w ≤ W) (hn : n ≤ 2 ^ p) {c : ℕ → ℤ}
    (h : ZFits w n c) : zSpread w W p n (zPack w n c) = zPack W n c := by
  have hlt : ∀ q < n, (c q + 2 ^ (w - 1)).toNat < 2 ^ w := toNat_slots_lt hw h
  have hf : ∀ k, (if k < n then (c k + 2 ^ (w - 1)).toNat else 0) < 2 ^ w := fun k ↦ by
    by_cases hk : k < n
    · rw [ite_eq_left hk]
      exact hlt k hk
    · rw [ite_eq_right hk]
      exact Nat.two_pow_pos w
  have e1 : packSlots w n (fun q ↦ (c q + 2 ^ (w - 1)).toNat) =
      packSlots w n fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0 :=
    packSlots_congr fun k hk ↦ (ite_eq_left hk).symm
  have e2 : packSlots w (2 ^ p) (fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0) =
      packSlots w n fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0 :=
    packSlots_of_zero hn fun i hi _ ↦ ite_eq_right (not_lt.mpr hi)
  have e3 : packSlots W (2 ^ p) (fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0) =
      packSlots W n fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0 :=
    packSlots_of_zero hn fun i hi _ ↦ ite_eq_right (not_lt.mpr hi)
  have e4 : packSlots W n (fun k ↦ if k < n then (c k + 2 ^ (w - 1)).toNat else 0) =
      packSlots W n fun q ↦ (c q + 2 ^ (w - 1)).toNat :=
    packSlots_congr fun k hk ↦ ite_eq_left hk
  have hβ : ((2 ^ (w - 1) : ℕ) : ℤ) = 2 ^ (w - 1) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hside : ∀ q < n, 0 ≤ c q + ((2 ^ (w - 1) : ℕ) : ℤ) ∧
      c q + ((2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ W := fun q hq ↦ by
    have hq' := h q hq
    have hpw := pow_sub_one_mul hw.ne' (2 : ℤ)
    have hpow : (2 : ℤ) ^ w ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    rw [hβ]
    constructor <;> linarith [hq'.1, hq'.2]
  have hconst := zPack_add_const (lt_of_lt_of_le hw hW) (2 ^ (w - 1)) hside
  simp only [hβ] at hconst
  unfold zSpread
  rw [zPack_biased_toNat hw h, e1, ← e2, spread_packSlots hW hf, e3, e4]
  change ((packSlots W n fun q ↦ (c q + 2 ^ (w - 1)).toNat : ℕ) : ℤ) -
    ((constSlots W n (2 ^ (w - 1)) : ℕ) : ℤ) = zPack W n c
  linarith

end CAS.Numerics
