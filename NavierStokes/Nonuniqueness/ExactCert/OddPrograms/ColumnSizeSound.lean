/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizes
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularNear
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularSizes
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The stored sizes of the angular rows bound the exact rows

## Motivation

The budget in `β` of a series of a stored odd field of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) weighs every angular column with the size of its exact angular row: the sum of the
absolute values of the coefficients in `θ` of the row. The kernel has compared a stored number
for every column with the stored row of the column (`oddColumnSizes_check`,
`profileColumnSizes_check`). Does the stored number bound the size of the exact row?

## The idea

The number that the kernel computes is the word-parallel sum `zAbsSum` of the signed row of the
stored row, plus a slack. Every slot of a stored row is at most `2^99` in absolute value, far
below the width of 224 bits, so the word-parallel sum is the sum of the absolute values of the
signed slots (`zAbsSum_zOfBiased`). Every slot over `2^80` is within `1 / 2^81` of the entry of
the exact row. So the absolute values of the 601 entries of an exact row add up to at most the
sum of the stored row over `2^80` plus `601 / 2^81`, and the slack `301` on the grid `2^-80`
covers `601 / 2`. For the profile there are 1401 slots and the slack is `701`.

## Main results

* `zAbsSum_zOfBiased` (scope: all widths `W`, all lengths `n`, all stored rows `x < 2^(W n)`
  whose signed slots are at most `2^g` with `g + 1` below the width and `n 2^g < 2^W - 1`):
  `zAbsSum` of the signed row of a stored row is the sum of the absolute values of its signed
  slots.
* `sum_abs_le_div_of_zAbsSum_zOfBiased_add_le` (all such stored rows, all real rows within `η`
  of the slots over `2^r`, all slacks that cover `n η`): the absolute values of the real row
  add up to at most `size / 2^r` for every number `size` that is at least the sum of the stored
  row plus the slack.
* `sum_abs_familyLaurent_le_oddColumnSize` (one example: the 13 families and the 150 columns
  of the stored angular rows of the odd fields): the absolute values of the 601 entries of
  `familyLaurent 150 f l` add up to at most `oddColumnSize f l / 2^80`.
* `sum_abs_profileFamilyLaurent_le_profileColumnSize` (one example: the 7 families and the 350
  columns of the stored angular rows of the profile): the same on 1401 slots with
  `profileColumnSize f l`.

## Relations

`oddColumnSizeOf`, `oddColumnSize`, `oddColumnSizes_check`, `profileColumnSizeOf`,
`profileColumnSize`, `profileColumnSizes_check` (`ColumnSizes.lean`); `oddLam_size`
(`AngularSizes.lean`) and `November.opLamP_size` (`ExactCert/OperatorRows/LamSizes.lean`) for
the bound `2^99` of the slots; `abs_signedSlot_residualBase_lam_div_sub_le`,
`abs_signedSlot_residualBase_plam_div_sub_le`, `residualBase_lam`, `residualBase_plam`
(`AngularNear.lean`) for the distance from the exact rows, the facts behind the fields `near`
and `pnear` of `RowKernel.angularNear_of_base_eq`; `zOfBiased`, `zOfBiased_eq_zPack`
(`Exact/Transport/RowPrograms.lean`, `RowSpec.lean`); SymLean's `zAbsSum`, `zAbsSum_zPack`
(`CAS/Numerics/PackedSignedRows.lean`) and `slotLookup_lt`
(`Upstream/SymLean/Numerics/StoredRowEntries.lean`). `storedSizeCheck_spec`
(`Exact/InverseResidual/StoredRowSizes.lean`) has the equality of `zAbsSum_zOfBiased` inside
its proof, with the bound of the slots from a guard; the two general statements here are
declared in its namespace and belong next to it. The sizes are the column norms of the masses
of the data rows of a field (`RowMasses`, `rowMasses_tableMass`,
`Exact/OddPrograms/BandMass.lean`) and the hypothesis on the angular rows of the budgets of
the leaves.

## What stays open

Nothing for the stored sizes. The slack is half a unit of the grid for every slot of every
family. A family whose stored entries are the exact entries needs none; no statement here
says which families these are.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased zOfBiased_eq_zPack)

/-- **The word-parallel sum of the absolute values of a stored row.** For every width `W`,
length `n` and stored row `x < 2 ^ (W n)` whose signed slots are at most `2 ^ g` in absolute
value, with `g + 1 < W` and `n 2 ^ g < 2 ^ W - 1`: `zAbsSum W n` of the signed row
`zOfBiased W n x` is the sum of the absolute values of the `n` signed slots of `x`. -/
theorem zAbsSum_zOfBiased {W n g x : ℕ} (hg : g + 1 < W) (hx : x < 2 ^ (W * n))
    (hc : ∀ q < n, |signedSlot W q x| ≤ 2 ^ g) (hn : n * 2 ^ g < 2 ^ W - 1) :
    (zAbsSum W n (zOfBiased W n x) : ℤ) = ∑ q ∈ range n, |signedSlot W q x| := by
  rw [zOfBiased_eq_zPack (by omega) hx]
  exact zAbsSum_zPack hg hc hn

/-- **The size of a real row from a stored row near it.** Let `x < 2 ^ (W n)` be a stored row
whose signed slots are at most `2 ^ g` in absolute value, with `g + 1 < W` and
`n 2 ^ g < 2 ^ W - 1`. Let every entry `R q`, `q < n`, of a real row be within `η` of the
signed slot `q` of `x` over `2 ^ r`, and let the natural number `slack` over `2 ^ r` be at
least `n η`. Then for every natural number `size` that is at least `zAbsSum` of the signed row
of `x` plus `slack`, the absolute values of the `n` entries of `R` add up to at most
`size / 2 ^ r`. For all widths, lengths, grids and rows. -/
theorem sum_abs_le_div_of_zAbsSum_zOfBiased_add_le {W n g r slack size x : ℕ} {R : ℕ → ℝ}
    {η : ℝ} (hg : g + 1 < W) (hx : x < 2 ^ (W * n)) (hc : ∀ q < n, |signedSlot W q x| ≤ 2 ^ g)
    (hn : n * 2 ^ g < 2 ^ W - 1)
    (hnear : ∀ q < n, |(signedSlot W q x : ℝ) / 2 ^ r - R q| ≤ η)
    (hslack : n * η ≤ (slack : ℝ) / 2 ^ r)
    (hsize : zAbsSum W n (zOfBiased W n x) + slack ≤ size) :
    ∑ q ∈ range n, |R q| ≤ (size : ℝ) / 2 ^ r := by
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  -- the sum of the absolute values of the signed slots, as a real number
  have hsum : ∑ q ∈ range n, |(signedSlot W q x : ℝ)| =
      (zAbsSum W n (zOfBiased W n x) : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (zAbsSum_zOfBiased hg hx hc hn)
    rw [Int.cast_natCast, Int.cast_sum] at h
    rw [h]
    exact sum_congr rfl fun q _ ↦ by rw [Int.cast_abs]
  -- an entry of the real row against its slot
  have hentry : ∀ q ∈ range n, |R q| ≤ |(signedSlot W q x : ℝ)| / 2 ^ r + η := fun q hq ↦ by
    have h1 := abs_sub_abs_le_abs_sub (R q) ((signedSlot W q x : ℝ) / 2 ^ r)
    rw [abs_sub_comm, abs_div, abs_of_pos hp] at h1
    linarith [hnear q (mem_range.mp hq)]
  have hsize' : (zAbsSum W n (zOfBiased W n x) : ℝ) + slack ≤ size := by
    exact_mod_cast hsize
  calc ∑ q ∈ range n, |R q|
      ≤ ∑ q ∈ range n, (|(signedSlot W q x : ℝ)| / 2 ^ r + η) := sum_le_sum hentry
    _ = (∑ q ∈ range n, |(signedSlot W q x : ℝ)|) / 2 ^ r + n * η := by
        rw [sum_add_distrib, sum_div, sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((zAbsSum W n (zOfBiased W n x) : ℝ) + slack) / 2 ^ r := by
        rw [hsum, add_div]
        exact add_le_add le_rfl hslack
    _ ≤ (size : ℝ) / 2 ^ r := div_le_div_of_nonneg_right hsize' hp.le

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
  (sum_abs_le_div_of_zAbsSum_zOfBiased_add_le)
open NavierStokes.Nonuniqueness.Exact.November (opLamP opLamP_size)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased)

/-- **The stored size of an angular row of the odd fields bounds the exact row.** For the 13
families `f` and the 150 columns `l` of the stored rows `oddLam`: the absolute values of the
601 entries of the exact row `familyLaurent 150 f l` add up to at most the stored size
`oddColumnSize f l` over `2 ^ 80`. The stored size passed the kernel check
`oddColumnSizes_check` against the sum of the absolute values of the stored row plus `301`,
and every stored entry over `2 ^ 80` is within `1 / 2 ^ 81` of the exact entry. -/
theorem sum_abs_familyLaurent_le_oddColumnSize {f : ℕ} (hf : f < 13) (l : Fin 150) :
    ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ (oddColumnSize f l : ℝ) / 2 ^ 80 := by
  have hnear : ∀ q < 601,
      |(signedSlot 224 q (slotLookup (224 * 601) 0 8 (oddLam f) l) : ℝ) / 2 ^ 80 -
        familyLaurent 150 f l q| ≤ 1 / 2 ^ 81 := fun q hq ↦ by
    have h := abs_signedSlot_residualBase_lam_div_sub_le 0 0 0 0 hf l hq
    rw [residualBase_lam] at h
    exact h
  have hsize : zAbsSum 224 601 (zOfBiased 224 601 (slotLookup (224 * 601) 0 8 (oddLam f) l)) +
      301 ≤ oddColumnSize f l :=
    Nat.le_of_ble_eq_true (natAll_spec (oddColumnSizes_check f hf) l.isLt)
  exact sum_abs_le_div_of_zAbsSum_zOfBiased_add_le (g := 99) (by norm_num)
    (slotLookup_lt (224 * 601) 0 8 (oddLam f) l) (oddLam_size hf l.isLt).1 (by norm_num) hnear
    (by norm_num) hsize

/-- **The stored size of an angular row of the profile bounds the exact row.** For the 7
families `f` and the 350 columns `l` of the stored rows `November.opLamP`: the absolute values
of the 1401 entries of the exact row `profileFamilyLaurent 350 f l` add up to at most the
stored size `profileColumnSize f l` over `2 ^ 80`. The stored size passed the kernel check
`profileColumnSizes_check` against the sum of the absolute values of the stored row plus
`701`, and every stored entry over `2 ^ 80` is within `1 / 2 ^ 81` of the exact entry. -/
theorem sum_abs_profileFamilyLaurent_le_profileColumnSize {f : ℕ} (hf : f < 7) (l : Fin 350) :
    ∑ q ∈ Finset.range 1401, |profileFamilyLaurent 350 f l q| ≤
      (profileColumnSize f l : ℝ) / 2 ^ 80 := by
  have hnear : ∀ q < 1401,
      |(signedSlot 224 q (slotLookup (224 * 1401) 0 9 (opLamP f) l) : ℝ) / 2 ^ 80 -
        profileFamilyLaurent 350 f l q| ≤ 1 / 2 ^ 81 := fun q hq ↦ by
    have h := abs_signedSlot_residualBase_plam_div_sub_le 0 0 0 0 hf l hq
    -- the base reads the rows `opLamP` (the definition of `residualBase`)
    rw [show (residualBase 0 0 0 0).plam f l = slotLookup (224 * 1401) 0 9 (opLamP f) l from
      rfl] at h
    exact h
  have hsize :
      zAbsSum 224 1401 (zOfBiased 224 1401 (slotLookup (224 * 1401) 0 9 (opLamP f) l)) + 701 ≤
        profileColumnSize f l :=
    Nat.le_of_ble_eq_true (natAll_spec (profileColumnSizes_check f hf) l.isLt)
  exact sum_abs_le_div_of_zAbsSum_zOfBiased_add_le (g := 99) (by norm_num)
    (slotLookup_lt (224 * 1401) 0 9 (opLamP f) l) (opLamP_size hf l.isLt).1 (by norm_num) hnear
    (by norm_num) hsize

end NavierStokes.Nonuniqueness.Exact.OddPrograms
