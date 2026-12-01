/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExprL1
import Mathlib.Tactic.Positivity

/-!
# Row expressions at integer leaves on grids: the entries over the reals and their distance

## Motivation

A certificate holds the leaves and the scalars of a row expression as integers on grids
`2 ^ -p i`, `2 ^ -s k`, and knows how far these are from exact real leaves and scalars in the
sum of absolute values. How far are the integer entries of the expression, over the grid of
the expression, from the entries at the exact leaves? And which sum of absolute values does a
kernel check of a packed row bound, if the row has fewer entries than slots?

## The idea

The integer entries of an expression are `2 ^ scale` times the entries at the leaves and
scalars divided by their grids (`RowExpr.cast_coeff`), so dividing by `2 ^ scale` gives the
entries of the same expression at real leaves. The distance to the entries at exact leaves is
then `RowExpr.sum_abs_coeff_sub_le`, with the integer family as the one whose sizes are known.
A packed row of `n` entries is the packed row of `N ≥ n` entries that vanish past `n`, so the
sum of absolute values that `zAbsSum` computes on `N` slots is the sum over the `n` entries.

## Main results

* `zAbsSum_zPack_of_le` (scope: all widths, all rows with `n ≤ N` entries bounded by `2 ^ g`):
  `zAbsSum W N (zPack W n c) = ∑ q < n, |c q|`.
* `RowExpr.cast_coeff_div` (scope: all expressions with sums of rows of one scale): the integer
  entries over `2 ^ scale` are the entries at the leaves `c i q / 2 ^ p i` and the scalars
  `z k / 2 ^ s k`.
* `RowExpr.sum_abs_cast_coeff_div_sub_le` (the same scope, all exact leaves and scalars): the
  sum over `N ≥ len` slots of the absolute differences of the integer entries over
  `2 ^ scale` and the entries at exact leaves is at most `RowExpr.err1`, with the distances and
  the sizes of the integer leaves over their grids.

## Relations

`RowExpr.cast_coeff`, `RowExpr.scale`, `RowExpr.Scaled` (`RowExpr.lean`); `RowExpr.err1`,
`RowExpr.sum_abs_coeff_sub_le`, `RowExpr.sum_abs_coeff_sub_eq` (`RowExprL1.lean`);
`zAbsSum_zPack`, `zPack_extend`, `zPack_congr` ([PackedSignedRows](PackedSignedRows.lean)).
Staged for SymLean. The first user is the certificate of (4.77) of the nonuniqueness proof of
Hou, Wang and Yang in BlowupZoo (`NavierStokes/Nonuniqueness/Exact/InverseResidual/
OperatorRowNear.lean`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **The sum of the absolute values of a packed row read with more slots.** For a row of
`n ≤ N` entries of absolute value at most `2 ^ g`, with `g + 1 < W` and
`N 2 ^ g < 2 ^ W - 1`, `zAbsSum W N` of the row is `∑ q < n, |c q|`. -/
theorem zAbsSum_zPack_of_le {W n N g : ℕ} (hg : g + 1 < W) (hnN : n ≤ N) {c : ℕ → ℤ}
    (hc : ∀ q < n, |c q| ≤ 2 ^ g) (hN : N * 2 ^ g < 2 ^ W - 1) :
    (zAbsSum W N (zPack W n c) : ℤ) = ∑ q ∈ range n, |c q| := by
  have e1 : zPack W N (fun q ↦ if q < n then c q else 0) =
      zPack W n fun q ↦ if q < n then c q else 0 :=
    zPack_extend hnN fun q hq _ ↦ ite_eq_right (not_lt.mpr hq)
  have e2 : zPack W n (fun q ↦ if q < n then c q else 0) = zPack W n c :=
    zPack_congr fun q hq ↦ ite_eq_left hq
  have hc' : ∀ q < N, |(if q < n then c q else 0)| ≤ 2 ^ g := fun q _ ↦ by
    by_cases hq : q < n
    · rw [ite_eq_left hq]
      exact hc q hq
    · rw [ite_eq_right hq, abs_zero]
      positivity
  have e3 : ∑ q ∈ range n, |(if q < n then c q else 0)| =
      ∑ q ∈ range N, |(if q < n then c q else 0)| :=
    sum_subset (range_subset_range.2 hnN) fun q _ hq ↦ by
      have hnq : ¬ q < n := by simpa using hq
      rw [ite_eq_right hnq, abs_zero]
  have e4 : ∑ q ∈ range n, |(if q < n then c q else 0)| = ∑ q ∈ range n, |c q| :=
    sum_congr rfl fun q hq ↦ by rw [ite_eq_left (mem_range.mp hq)]
  rw [← e2, ← e1, zAbsSum_zPack hg hc' hN, ← e3, e4]

namespace RowExpr

variable {ι κ : Type}

/-- **The integer entries of an expression over its grid are the entries at the leaves and
scalars over their grids**, when every sum of the expression adds rows of the same scale. -/
theorem cast_coeff_div {n : ι → ℕ} {p : ι → ℕ} {s : κ → ℕ} (c : ι → ℕ → ℤ) (z : κ → ℤ)
    (e : RowExpr ι κ) (he : Scaled p s e) (q : ℕ) :
    ((coeff n c z e q : ℤ) : ℝ) / 2 ^ scale p s e =
      coeff n (fun i q ↦ (c i q : ℝ) / 2 ^ p i) (fun k ↦ (z k : ℝ) / 2 ^ s k) e q := by
  have h2 : ∀ m : ℕ, (2 : ℝ) ^ m ≠ 0 := fun m ↦ pow_ne_zero m two_ne_zero
  rw [cast_coeff (n := n) (p := p) (s := s) (c := c) (z := z)
    (ρ := fun i q ↦ (c i q : ℝ) / 2 ^ p i) (ζ := fun k ↦ (z k : ℝ) / 2 ^ s k)
    (fun i _ _ ↦ (mul_div_cancel₀ _ (h2 (p i))).symm)
    (fun k ↦ (mul_div_cancel₀ _ (h2 (s k))).symm) e he q,
    mul_div_cancel_left₀ _ (h2 _)]

/-- **The distance of the integer entries of an expression over its grid from the entries at
exact leaves, in the sum of absolute values.** If the integer leaves over their grids
`2 ^ p i` are within `ε₁ i` of the exact leaves `ρ i` in the sum of absolute values and have
sums of absolute values at most `S i`, and the integer scalars over their grids `2 ^ s k` are
within `δ k` of the exact scalars `ζ k` and at most `Z k` in absolute value, then the sum over
`N ≥ len` slots of the absolute differences of the integer entries over `2 ^ scale` and the
entries at the exact leaves is at most `err1`. -/
theorem sum_abs_cast_coeff_div_sub_le {n : ι → ℕ} {p : ι → ℕ} {s : κ → ℕ} {c : ι → ℕ → ℤ}
    {z : κ → ℤ} {ρ : ι → ℕ → ℝ} {ζ : κ → ℝ} {ε₁ S : ι → ℝ} {δ Z : κ → ℝ}
    (hρ : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i - ρ i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (n i), |(c i q : ℝ) / 2 ^ p i| ≤ S i)
    (hζ : ∀ k, |(z k : ℝ) / 2 ^ s k - ζ k| ≤ δ k) (hZ : ∀ k, |(z k : ℝ) / 2 ^ s k| ≤ Z k)
    (e : RowExpr ι κ) (he : Scaled p s e) {N : ℕ} (hN : len n e ≤ N) :
    ∑ q ∈ range N, |((coeff n c z e q : ℤ) : ℝ) / 2 ^ scale p s e - coeff n ρ ζ e q| ≤
      err1 ε₁ S δ Z e := by
  have h := sum_abs_coeff_sub_le (ρ := ρ) (ρ' := fun i q ↦ (c i q : ℝ) / 2 ^ p i) (ζ := ζ)
    (ζ' := fun k ↦ (z k : ℝ) / 2 ^ s k)
    (fun i ↦ le_of_eq_of_le (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _) (hρ i)) hS
    (fun k ↦ le_of_eq_of_le (abs_sub_comm _ _) (hζ k)) hZ e
  have h' := (sum_abs_coeff_sub_eq n ρ (fun i q ↦ (c i q : ℝ) / 2 ^ p i) ζ
    (fun k ↦ (z k : ℝ) / 2 ^ s k) e hN).trans_le h
  refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) h'
  rw [cast_coeff_div c z e he q, abs_sub_comm]

end RowExpr

end CAS.Numerics
