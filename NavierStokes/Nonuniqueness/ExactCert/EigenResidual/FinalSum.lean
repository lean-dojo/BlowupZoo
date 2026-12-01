/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Chain

/-!
# The sums over the nodes of the period as sums of integers

## Motivation

`EigenResidual.Assembly` bounds the energy of the residual by a sum over the nodes of the
period of upper products `upperProd (whi i) (lo i) (hi i)`, and the mass from below by a sum of
lower products. The weights come as pairs of natural numbers over a power of two plus a
decimal of `π`, the row sums as stored natural numbers over a fixed unit, widened by `κ`, `ρ`
and `δ`. Which sums of integers bound the two sums, so that the kernel can compare them?

## The idea

An upper product grows when its interval `[lo, hi]` grows, and a lower product decreases. For a
weight `w / D_W` and an interval `[lo / D_S, hi / D_S]` with integers `w`, `lo`, `hi`, the upper
product is the integer `upperProdInt w lo hi` over `D_W D_S`: the sign of the weight is the
sign of `w`. So the sum of the upper products is at most a sum of integers over `D_W D_S`.

For `κ = 2^-k` and `ρ = 2^-r` the widened ends of a row sum with the stored number `st`, the
tolerance `tl` and the unit `U` are fractions with the denominators `2^k U` and
`(2^k + 1) 2^r U`. The term of `δ` is the same for every row; it is replaced by a constant `C`
above it.

## Main results

All for real and integer data of any size (scope: all).

* `upperProd_le_upperProd`, `lowerProd_le_lowerProd`: the products are monotone in the
  interval.
* `upperProdInt`, `lowerProdInt`, `upperProd_div`, `lowerProd_div`: the products of integer
  data.
* `sum_upperProd_le_of_int`, `le_sum_lowerProd_of_int`: the two sums over the nodes against
  sums of integers.
* `rowUpper_le_of_int`, `int_le_rowLower`: the widened ends of a row sum against integer
  numerators, in the forms of `integral_inner_rawResidual_le_of_rowChecks`.
* `weightUpper_eq_int`, `weightLower_eq_int`: the ends of the enclosure of a weight of the
  period rule as integers over `4 · 10^20 N 2^(63 + g)`.

## Relations

`upperProd`, `lowerProd` are those of `EigenResidual.Chain`. The forms of the row ends are
those of the hypothesis `hQ` of the two theorems of `EigenResidual.Assembly`, with
`κ q = 1 / 2 ^ k` and `ρ = 1 / 2 ^ r`. The ends of a weight are those of
`quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`).

## What stays open

The integers of the November instance (the 8032 weights, the constants `C`, the two sums) and
their comparison are not here: the generator writes them into `EigenResidual.FinalSums` and
`FinalBounds`, from the exact row sums of its mirror.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open Finset

/-- An upper product grows when its interval grows, for every weight. -/
theorem upperProd_le_upperProd {w lo hi lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    upperProd w lo hi ≤ upperProd w lo' hi' := by
  unfold upperProd
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hhi h
  · exact mul_le_mul_of_nonpos_left hlo (not_le.mp h).le

/-- A lower product decreases when its interval grows, for every weight. -/
theorem lowerProd_le_lowerProd {w lo hi lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    lowerProd w lo' hi' ≤ lowerProd w lo hi := by
  unfold lowerProd
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hlo h
  · exact mul_le_mul_of_nonpos_left hhi (not_le.mp h).le

/-- The upper product of integer data: `w · hi` if `w ≥ 0` and `w · lo` otherwise. -/
def upperProdInt (w lo hi : ℤ) : ℤ := if 0 ≤ w then w * hi else w * lo

/-- The lower product of integer data: `w · lo` if `w ≥ 0` and `w · hi` otherwise. -/
def lowerProdInt (w lo hi : ℤ) : ℤ := if 0 ≤ w then w * lo else w * hi

/-- The sign of an integer over a positive denominator is the sign of the integer. -/
private theorem div_nonneg_iff_int (w : ℤ) {D : ℝ} (hD : 0 < D) :
    (0 : ℝ) ≤ (w : ℝ) / D ↔ 0 ≤ w := by
  rw [le_div_iff₀ hD, zero_mul, Int.cast_nonneg_iff]

/-- The upper product of fractions with positive denominators `D_W`, `D_S` is the upper
product of the integer numerators over `D_W D_S`. -/
theorem upperProd_div (w lo hi : ℤ) {DW DS : ℝ} (hDW : 0 < DW) (hDS : 0 < DS) :
    upperProd ((w : ℝ) / DW) ((lo : ℝ) / DS) ((hi : ℝ) / DS) =
      (upperProdInt w lo hi : ℝ) / (DW * DS) := by
  unfold upperProd upperProdInt
  by_cases h : 0 ≤ w
  · rw [ite_eq_left ((div_nonneg_iff_int w hDW).mpr h), ite_eq_left h]
    push_cast
    field_simp
  · rw [ite_eq_right (fun h' ↦ h ((div_nonneg_iff_int w hDW).mp h')), ite_eq_right h]
    push_cast
    field_simp

/-- The lower product of fractions with positive denominators `D_W`, `D_S` is the lower
product of the integer numerators over `D_W D_S`. -/
theorem lowerProd_div (w lo hi : ℤ) {DW DS : ℝ} (hDW : 0 < DW) (hDS : 0 < DS) :
    lowerProd ((w : ℝ) / DW) ((lo : ℝ) / DS) ((hi : ℝ) / DS) =
      (lowerProdInt w lo hi : ℝ) / (DW * DS) := by
  unfold lowerProd lowerProdInt
  by_cases h : 0 ≤ w
  · rw [ite_eq_left ((div_nonneg_iff_int w hDW).mpr h), ite_eq_left h]
    push_cast
    field_simp
  · rw [ite_eq_right (fun h' ↦ h ((div_nonneg_iff_int w hDW).mp h')), ite_eq_right h]
    push_cast
    field_simp

/-- **The sum of the upper products against a sum of integers.** If the weight bounds are
`wU i / D_W` and the intervals `[lo i, hi i]` lie in `[loN i / D_S, hiN i / D_S]`, then the
sum of the upper products is at most the sum of the integer upper products over `D_W D_S`. -/
theorem sum_upperProd_le_of_int {n : ℕ} {whi lo hi : ℕ → ℝ} {wU loN hiN : ℕ → ℤ} {DW DS : ℝ}
    (hDW : 0 < DW) (hDS : 0 < DS) (hw : ∀ i < n, whi i = (wU i : ℝ) / DW)
    (hlo : ∀ i < n, (loN i : ℝ) / DS ≤ lo i) (hhi : ∀ i < n, hi i ≤ (hiN i : ℝ) / DS) :
    ∑ i ∈ range n, upperProd (whi i) (lo i) (hi i) ≤
      ((∑ i ∈ range n, upperProdInt (wU i) (loN i) (hiN i) : ℤ) : ℝ) / (DW * DS) := by
  rw [Int.cast_sum, sum_div]
  refine sum_le_sum fun i hi' ↦ ?_
  have hi'' := mem_range.mp hi'
  rw [hw i hi'', ← upperProd_div _ _ _ hDW hDS]
  exact upperProd_le_upperProd (hlo i hi'') (hhi i hi'')

/-- **The sum of the lower products against a sum of integers.** The twin of
`sum_upperProd_le_of_int` with lower weight bounds `wL i / D_W`. -/
theorem le_sum_lowerProd_of_int {n : ℕ} {wlo lo hi : ℕ → ℝ} {wL loN hiN : ℕ → ℤ} {DW DS : ℝ}
    (hDW : 0 < DW) (hDS : 0 < DS) (hw : ∀ i < n, wlo i = (wL i : ℝ) / DW)
    (hlo : ∀ i < n, (loN i : ℝ) / DS ≤ lo i) (hhi : ∀ i < n, hi i ≤ (hiN i : ℝ) / DS) :
    ((∑ i ∈ range n, lowerProdInt (wL i) (loN i) (hiN i) : ℤ) : ℝ) / (DW * DS) ≤
      ∑ i ∈ range n, lowerProd (wlo i) (lo i) (hi i) := by
  rw [Int.cast_sum, sum_div]
  refine sum_le_sum fun i hi' ↦ ?_
  have hi'' := mem_range.mp hi'
  rw [hw i hi'', ← lowerProd_div _ _ _ hDW hDS]
  exact lowerProd_le_lowerProd (hlo i hi'') (hhi i hi'')

/-- **The upper end of a widened row sum against an integer numerator.** For `κ = 2^-k`, a
stored sum `st`, a tolerance `tl`, a unit `U > 0` and a constant `C` above
`(1 + 2^k) · 3δ² · 2^k U`:
`(1 + κ) (st + tl) / U + (1 + 1/κ) 3δ² ≤ ((2^k + 1) (st + tl) + C) / (2^k U)`. -/
theorem rowUpper_le_of_int (st tl k : ℕ) {U δ C : ℝ} (hU : 0 < U)
    (hC : (1 + 2 ^ k) * (3 * δ ^ 2) * (2 ^ k * U) ≤ C) :
    (1 + 1 / 2 ^ k) * (((st : ℝ) + tl) / U) + (1 + 1 / (1 / 2 ^ k)) * (3 * δ ^ 2) ≤
      ((2 ^ k + 1) * ((st : ℝ) + tl) + C) / (2 ^ k * U) := by
  rw [one_div_one_div, le_div_iff₀ (by positivity)]
  have e : ((1 + 1 / 2 ^ k) * (((st : ℝ) + tl) / U) + (1 + 2 ^ k) * (3 * δ ^ 2)) *
      (2 ^ k * U) = (2 ^ k + 1) * ((st : ℝ) + tl) + (1 + 2 ^ k) * (3 * δ ^ 2) * (2 ^ k * U) := by
    field_simp
  rw [e]
  linarith

/-- **An integer numerator against the lower end of a widened row sum.** For `κ = 2^-k`,
`ρ = 2^-r`, a stored sum `st`, a tolerance `tl`, a unit `U > 0` and a constant `C` above
`(1 + 2^k) · 3δ² · 2^r U`:
`2^k ((2^r - 1) (st - tl) - C) / ((2^k + 1) 2^r U) ≤
((1 - ρ) (st - tl) / U - (1 + 1/κ) 3δ²) / (1 + κ)`. -/
theorem int_le_rowLower (st tl k r : ℕ) {U δ C : ℝ} (hU : 0 < U)
    (hC : (1 + 2 ^ k) * (3 * δ ^ 2) * (2 ^ r * U) ≤ C) :
    2 ^ k * ((2 ^ r - 1) * ((st : ℝ) - tl) - C) / ((2 ^ k + 1) * (2 ^ r * U)) ≤
      ((1 - 1 / 2 ^ r) * (((st : ℝ) - tl) / U) - (1 + 1 / (1 / 2 ^ k)) * (3 * δ ^ 2)) /
        (1 + 1 / 2 ^ k) := by
  rw [one_div_one_div]
  have e : ((1 - 1 / 2 ^ r) * (((st : ℝ) - tl) / U) - (1 + 2 ^ k) * (3 * δ ^ 2)) /
      (1 + 1 / 2 ^ k) =
        2 ^ k * ((2 ^ r - 1) * ((st : ℝ) - tl) - (1 + 2 ^ k) * (3 * δ ^ 2) * (2 ^ r * U)) /
          ((2 ^ k + 1) * (2 ^ r * U)) := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The upper end of the enclosure of a weight of the period rule, with `π` to 20 decimals
from above, as an integer over `4 · 10^20 · N 2^(63 + g)`. -/
theorem weightUpper_eq_int (p : ℤ) {N : ℝ} (hN : 0 < N) (g : ℕ) :
    (p : ℝ) / (N * 2 ^ (63 + g)) + 3.14159265358979323847 / (4 * N) =
      ((p * (4 * 10 ^ 20) + 314159265358979323847 * 2 ^ (63 + g) : ℤ) : ℝ) /
        (4 * 10 ^ 20 * (N * 2 ^ (63 + g))) := by
  push_cast
  field_simp
  norm_num
  ring

/-- The lower end of the enclosure of a weight of the period rule, with `π` to 20 decimals
from below, as an integer over `4 · 10^20 · N 2^(63 + g)`. -/
theorem weightLower_eq_int (p : ℤ) {N : ℝ} (hN : 0 < N) (g : ℕ) :
    (p : ℝ) / (N * 2 ^ (63 + g)) + 3.14159265358979323846 / (4 * N) =
      ((p * (4 * 10 ^ 20) + 314159265358979323846 * 2 ^ (63 + g) : ℤ) : ℝ) /
        (4 * 10 ^ 20 * (N * 2 ^ (63 + g))) := by
  push_cast
  field_simp
  norm_num
  ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
