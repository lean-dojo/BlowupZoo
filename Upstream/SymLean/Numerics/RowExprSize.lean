/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExprGrid

/-!
# Row expressions at integer leaves on grids: the sizes of the entries

## Motivation

A certificate that pairs two integer rows with a third in slots of a fixed width has to know
how large the sum of the absolute values of a row is. For the entries of a row expression at
integer leaves and scalars on grids: how large are they, in terms of the sizes of the leaves
and of the scalars over their grids?

## The idea

Over the grid `2 ^ -scale` the integer entries are the entries of the expression at the
leaves and scalars over their grids (`RowExpr.cast_coeff_div`), and the entries of an
expression at real leaves are bounded by `RowExpr.size`, entry by entry and in the sum of
absolute values. Multiplying by `2 ^ scale` gives the integer statement.

## Main results

* `RowExpr.abs_cast_coeff_div_le`, `RowExpr.sum_abs_cast_coeff_div_le` (scope: all expressions
  with sums of rows of one scale, all integer leaves and scalars): an entry over `2 ^ scale`,
  and the sum over `N ≥ len` slots of the absolute values of the entries over `2 ^ scale`, are
  at most `size S Z e`, with the sizes of the integer leaves and scalars over their grids.
* `RowExpr.abs_coeff_le_of_size`, `RowExpr.sum_abs_coeff_le_of_size` (the same scope, every
  integer `Sx` with `2 ^ scale * size S Z e ≤ Sx`): an integer entry, and the sum of the
  absolute values of the integer entries, are at most `Sx`.
* `sum_abs_le_of_zAbsSum_zPack_le` (scope: all widths, all rows of `n ≤ N` entries bounded by
  `2 ^ g`): if the sum of absolute values that a check computes on the `N` slots of the packed
  row is at most `cap`, then `∑ q < n, |c q| ≤ cap`.

## Relations

`zAbsSum_zPack_of_le`, `RowExpr.cast_coeff_div` (`RowExprGrid.lean`); `RowExpr.size`,
`RowExpr.abs_coeff_le`, `RowExpr.sum_abs_coeff_le`, `RowExpr.sum_abs_coeff_eq`
(`RowExpr.lean`). Staged for SymLean.
The first user is the certificate of (4.77) of the nonuniqueness proof of Hou, Wang and Yang in
BlowupZoo: the hypotheses `hSx`, `hSy0`, `hSy1` of `polar_program_row_le`
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/OperatorRowProgram.lean`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **The sum of the absolute values of the entries of a packed row from a bound of its
checked sum.** For a row of `n ≤ N` entries of absolute value at most `2 ^ g`, with `g + 1 < W`
and `N 2 ^ g < 2 ^ W - 1`: if `zAbsSum W N` of the packed row is at most `cap`, then
`∑ q < n, |c q| ≤ cap`. -/
theorem sum_abs_le_of_zAbsSum_zPack_le {W n N g cap : ℕ} (hg : g + 1 < W) (hnN : n ≤ N)
    {c : ℕ → ℤ} (hc : ∀ q < n, |c q| ≤ 2 ^ g) (hN : N * 2 ^ g < 2 ^ W - 1)
    (hcap : zAbsSum W N (zPack W n c) ≤ cap) : ∑ q ∈ range n, |c q| ≤ (cap : ℤ) := by
  rw [← zAbsSum_zPack_of_le hg hnN hc hN]
  exact_mod_cast hcap

namespace RowExpr

variable {ι κ : Type} {n : ι → ℕ} {p : ι → ℕ} {s : κ → ℕ} {c : ι → ℕ → ℤ} {z : κ → ℤ}
  {S : ι → ℝ} {Z : κ → ℝ}

/-- **The size of an integer entry of an expression over its grid.** If the integer leaves
over their grids `2 ^ p i` have sums of absolute values at most `S i` and the integer scalars
over their grids `2 ^ s k` are at most `Z k` in absolute value, then every integer entry of the
expression over `2 ^ scale` is at most `size S Z e` in absolute value. -/
theorem abs_cast_coeff_div_le
    (hS : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i| ≤ S i)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ s k| ≤ Z k) (e : RowExpr ι κ) (he : Scaled p s e) (q : ℕ) :
    |((coeff n c z e q : ℤ) : ℝ) / 2 ^ scale p s e| ≤ size S Z e := by
  rw [cast_coeff_div c z e he q]
  exact abs_coeff_le hS hZ e q

/-- **The sum of the absolute values of the integer entries of an expression over its grid**
is at most `size S Z e`, on every range of `N ≥ len` slots, under the hypotheses of
`abs_cast_coeff_div_le`. -/
theorem sum_abs_cast_coeff_div_le
    (hS : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i| ≤ S i)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ s k| ≤ Z k) (e : RowExpr ι κ) (he : Scaled p s e) {N : ℕ}
    (hN : len n e ≤ N) :
    ∑ q ∈ range N, |((coeff n c z e q : ℤ) : ℝ) / 2 ^ scale p s e| ≤ size S Z e := by
  have h := sum_abs_coeff_le hS hZ e
  have h' := (sum_abs_coeff_eq n (fun i q ↦ (c i q : ℝ) / 2 ^ p i)
    (fun k ↦ (z k : ℝ) / 2 ^ s k) e hN).trans_le h
  refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) h'
  rw [cast_coeff_div c z e he q]

/-- **An integer entry of an expression** is at most every integer `Sx` with
`2 ^ scale * size S Z e ≤ Sx` in absolute value, under the hypotheses of
`abs_cast_coeff_div_le`. This is the bound of the entries that a packed row needs before its
slots can be read. -/
theorem abs_coeff_le_of_size
    (hS : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i| ≤ S i)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ s k| ≤ Z k) (e : RowExpr ι κ) (he : Scaled p s e) {Sx : ℤ}
    (hSx : 2 ^ scale p s e * size S Z e ≤ Sx) (q : ℕ) : |coeff n c z e q| ≤ Sx := by
  have h2 : (0 : ℝ) < 2 ^ scale p s e := pow_pos two_pos _
  have h := abs_cast_coeff_div_le hS hZ e he q
  rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at h
  have h4 : ((|coeff n c z e q| : ℤ) : ℝ) ≤ (Sx : ℝ) := by
    rw [Int.cast_abs]
    exact h.trans (le_of_eq_of_le (mul_comm _ _) hSx)
  exact Int.cast_le.mp h4

/-- **The sum of the absolute values of the integer entries of an expression** is at most
every integer `Sx` with `2 ^ scale * size S Z e ≤ Sx`, on every range of `N ≥ len` slots,
under the hypotheses of `abs_cast_coeff_div_le`. -/
theorem sum_abs_coeff_le_of_size
    (hS : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i| ≤ S i)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ s k| ≤ Z k) (e : RowExpr ι κ) (he : Scaled p s e) {N : ℕ}
    (hN : len n e ≤ N) {Sx : ℤ} (hSx : 2 ^ scale p s e * size S Z e ≤ Sx) :
    ∑ q ∈ range N, |coeff n c z e q| ≤ Sx := by
  have h2 : (0 : ℝ) < 2 ^ scale p s e := pow_pos two_pos _
  have h := sum_abs_cast_coeff_div_le hS hZ e he hN
  have h3 : ∑ q ∈ range N, |((coeff n c z e q : ℤ) : ℝ)| ≤ 2 ^ scale p s e * size S Z e := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h h2.le)
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [abs_div, abs_of_pos h2, mul_div_cancel₀ _ h2.ne']
  have h4 : ((∑ q ∈ range N, |coeff n c z e q| : ℤ) : ℝ) ≤ (Sx : ℝ) := by
    rw [Int.cast_sum]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ ↦ Int.cast_abs)) (h3.trans hSx)
  exact Int.cast_le.mp h4

end RowExpr

end CAS.Numerics
