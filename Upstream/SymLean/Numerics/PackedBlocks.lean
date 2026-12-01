/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSignedRows
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed packed rows side by side

## Motivation

A kernel program for several fields forms one signed row for each field and adds the rows up,
each moved to its own block of slots. Which packed row is the sum, entry by entry?

## The idea

A signed row is the integer `zPack W L c = ∑_x c x 2^(W x)`. Moving it up by `L j` slots
multiplies it by `2^(W L j)`, so its entry `x` lands at the slot `L j + x`. The blocks of
different `j` do not overlap, and a sum over `q < F L` is the sum over the blocks `j < F` of the
sums over `x < L` at `q = x + L j`. So the sum of the moved rows is the row whose entry `q` is
the entry `q % L` of the row `q / L`. No bound on the entries is needed: signed rows add up
without carries.

## Main results

Both for every width, every number and length of the blocks and all integer entries
(scope: all).

* `CAS.Numerics.zSum_zUp_zPack`: the sum over `j < F` of the rows `zPack W L (c j)` moved up by
  `L j` slots is `zPack W (F * L) fun q ↦ c (q / L) (q % L)`, for `0 < L`.
* `CAS.Numerics.zSum_zUp_eq_zPack`: the same for integers `x j` that are such rows for `j < F`.

## Relations

`zSum`, `zUp`, `zPack`, `zSum_eq`, `zUp_eq` (`CAS/Numerics/PackedSignedRows.lean`),
`sum_range_mul_eq` (`CAS/Numerics/PackedSpread.lean`). `zUp_zPack` there moves one row and pads
it with zeros. The twin for biased natural rows is `signedSlot_packSlots_mul`
(`PackedConcat.lean`). The first user is the row program of the residual of a stored odd field
of the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/OddPrograms/StageRows.lean`), whose first stages are formed
field by field.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **Signed rows side by side.** For `0 < L`, every width `W`, every number `F` of rows and
all integer entries `c j x`: the sum over `j < F` of the rows `zPack W L (c j)`, the row `j`
moved up by `L j` slots, is the packed row of `F L` slots whose entry `q` is the entry `q % L`
of the row `q / L`. No bound on the entries is needed. -/
theorem zSum_zUp_zPack {L : ℕ} (hL : 0 < L) (W F : ℕ) (c : ℕ → ℕ → ℤ) :
    zSum F (fun j ↦ zUp W (L * j) (zPack W L (c j))) =
      zPack W (F * L) fun q ↦ c (q / L) (q % L) := by
  have hR : zPack W (F * L) (fun q ↦ c (q / L) (q % L)) =
      ∑ j ∈ range F, ∑ x ∈ range L, c j x * 2 ^ (W * (x + L * j)) := by
    rw [zPack, Nat.mul_comm F L, sum_range_mul_eq]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun x hx ↦ ?_
    rw [Nat.add_mul_div_left x j hL, Nat.div_eq_of_lt (mem_range.mp hx), Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hx)]
  rw [hR, zSum_eq]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zUp_eq, zPack, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, ← pow_add, Nat.mul_add]

/-- **Integers that are signed rows, side by side.** If `x j = zPack W L (c j)` for `j < F`
and `0 < L`, the sum over `j < F` of the integers `x j`, each moved up by `L j` slots, is the
packed row of `F L` slots whose entry `q` is the entry `q % L` of the row `q / L`. This is
`zSum_zUp_zPack` for rows that are given by an equation. -/
theorem zSum_zUp_eq_zPack {L : ℕ} (hL : 0 < L) (W : ℕ) {F : ℕ} {x : ℕ → ℤ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ j < F, x j = zPack W L (c j)) :
    zSum F (fun j ↦ zUp W (L * j) (x j)) = zPack W (F * L) fun q ↦ c (q / L) (q % L) := by
  rw [← zSum_zUp_zPack hL W F c, zSum_eq, zSum_eq]
  exact sum_congr rfl fun j hj ↦ by rw [hx j (mem_range.mp hj)]

end CAS.Numerics
