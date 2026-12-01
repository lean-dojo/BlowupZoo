/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A11
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A12
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A13
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A22
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A23
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A33
public import NavierStokes.Nonuniqueness.Exact.Compensation.November
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.WordRows
public import CAS.Numerics.Tactic

/-!
# The coefficient rows of the November compensation matrix and their budgets

## Motivation

The certificate of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63)
reads the coefficients of `Q` as integers over `2¹²⁸` and needs two sums of their absolute
values. Are the stored rows the coefficients of the November `Q`, and how large are the sums?

## The idea

Each of the six tables has passed the test of its module, so the stored rows are the
coefficient rows of the expansion `compensation`. The two sums are natural numbers that the
kernel adds up from the rows: the total `∑ |q̂ₘₙ|` of an entry, and the sum weighted by the
`64`th power of an upper bound of the rate of each radial mode.

## Main results

All for one example, the November `Q`.

* `coefficientRows`, `rowsOf_compensation`: the rows are those of `compensation`.
* `coefficientRows_total`, `coefficientRows_remainder`: the two sums, at most `12 · 2 ^ 128` and
  `13 · 10 ^ 98 · 2 ^ 128 · 40000 ^ 64`.
* `compensation_slope`, `compensation_remainder`: the weighted budgets of order `1` and `64`
  are at most `516` and `13 · 10 ^ 98` for base rates up to `201 / 16`, the bound for all pairs
  of modes below the cut `100`.
* `remainder_constant_le`: the remainder constant of the rule with `24` panels is at most
  `2 ^ (-43)`.
* `coefficientRows_remainder_rate4`, `compensation_remainder_rate4`, `remainder_constant_rate4_le`
  and the same for `6`, `8`, `10`: for pairs of modes whose rates add up to at most `4`, `6`,
  `8`, `10` the budget of order `64` is at most `5 · 10 ^ 92`, `22 · 10 ^ 93`, `77 · 10 ^ 94`,
  `23 · 10 ^ 96`, and the remainder constant at most `2 ^ (-63)`, `2 ^ (-59)`, `2 ^ (-54)`,
  `2 ^ (-49)`.

## Relations

`rowsOf_of_checks`, `RowsOf.sum_abs_mul_pow_eq` (`Exact/Ball/Pairing/WordRows.lean`),
`slopeWeight_le`, `remainderWeightAt_le` (`Exact/Ball/Pairing/RadialRows.lean`). Level 8's March
matrix has the budget `6 · 10 ^ 98` and the constant `2 ^ (-44)`, for all pairs of modes.
`Radial.lean` and the tiles use the rows; the entry theorem uses the budgets.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The literals of the coefficient rows of the six entries `11, 12, 13, 22, 23, 33`. -/
def wideLit : Fin 6 → ℕ :=
  ![wideA11, wideA12, wideA13, wideA22, wideA23, wideA33]

/-- The coefficient rows of the entry `s` of the November `Q`. -/
def coefficientRows (s : Fin 6) : List ℕ := wideRows (wideLit s)

/-- **The stored rows are the coefficients of the November `Q`**: every coefficient of
`compensation` is its numerator over `2 ^ 128`. -/
theorem rowsOf_compensation : RowsOf compensation coefficientRows := by
  refine rowsOf_of_checks (table := compensationRows) (fun _ _ _ ↦ rfl) (fun _ ↦ Or.inl rfl)
    fun s ↦ ?_
  fin_cases s
  · exact wideA11_check
  · exact wideA12_check
  · exact wideA13_check
  · exact wideA22_check
  · exact wideA23_check
  · exact wideA33_check

/-- For each entry, the absolute numerators add up to at most `12 · 2 ^ 128`. -/
theorem coefficientRows_total :
    ∀ s : Fin 6, natSum 300 (rowAbsSum (coefficientRows s)) ≤ 12 * 2 ^ 128 := by
  cega [fast, batch := 1]

/-- **The budget of order `1`** of the November `Q`: at most `516` for base rates up to
`201 / 16`. -/
theorem compensation_slope (s : Fin 6) (ρ : ℝ) (hρ : ρ ≤ 201 / 16) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 1 ≤ 516 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  exact slopeWeight_le (coefficientRows_total s) hρ

/-- For each entry, the sum of the row budgets weighted by `(502500 + 3927 (m + 1)) ^ 64` is at
most `13 * 10 ^ 98 · 2 ^ 128 · 40000 ^ 64`: the check of the budget of order `64` for
all pairs of modes. -/
theorem coefficientRows_remainder : ∀ s : Fin 6,
    remainderWeightNatAt 502500 (coefficientRows s) ≤ 13 * 10 ^ 98 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- **The budget of order `64`** of the November `Q` for
all pairs of modes:
at most `13 * 10 ^ 98` for base rates between `0` and `1 / 16 + 25 / 2`. -/
theorem compensation_remainder (s : Fin 6) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16 + 25 / 2) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ (2 * 32) ≤ 13 * 10 ^ 98 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  have h := remainderWeightAt_le (coefficientRows_remainder s) hρ0 (by norm_num; linarith)
  rw [show ((13 * 10 ^ 98 : ℕ) : ℝ) = 13 * 10 ^ 98 by norm_num] at h
  exact h

/-- The remainder constant of the composite rule with `24` panels for the budgets `516` and
`13 * 10 ^ 98`: at most `2 ^ (-43)`. -/
theorem remainder_constant_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (13 * 10 ^ 98)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 43 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- For each entry, the sum of the row budgets weighted by `(162500 + 3927 (m + 1)) ^ 64` is at
most `5 * 10 ^ 92 · 2 ^ 128 · 40000 ^ 64`: the check of the budget of order `64` for
pairs of modes whose rates add up to at most `4`. -/
theorem coefficientRows_remainder_rate4 : ∀ s : Fin 6,
    remainderWeightNatAt 162500 (coefficientRows s) ≤ 5 * 10 ^ 92 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- **The budget of order `64`** of the November `Q` for
pairs of modes whose rates add up to at most `4`:
at most `5 * 10 ^ 92` for base rates between `0` and `1 / 16 + 4`. -/
theorem compensation_remainder_rate4 (s : Fin 6) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16 + 4) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ (2 * 32) ≤ 5 * 10 ^ 92 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  have h := remainderWeightAt_le (coefficientRows_remainder_rate4 s) hρ0 (by norm_num; linarith)
  rw [show ((5 * 10 ^ 92 : ℕ) : ℝ) = 5 * 10 ^ 92 by norm_num] at h
  exact h

/-- The remainder constant of the composite rule with `24` panels for the budgets `516` and
`5 * 10 ^ 92`: at most `2 ^ (-63)`. -/
theorem remainder_constant_rate4_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (5 * 10 ^ 92)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 63 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- For each entry, the sum of the row budgets weighted by `(242500 + 3927 (m + 1)) ^ 64` is at
most `22 * 10 ^ 93 · 2 ^ 128 · 40000 ^ 64`: the check of the budget of order `64` for
pairs of modes whose rates add up to at most `6`. -/
theorem coefficientRows_remainder_rate6 : ∀ s : Fin 6,
    remainderWeightNatAt 242500 (coefficientRows s) ≤ 22 * 10 ^ 93 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- **The budget of order `64`** of the November `Q` for
pairs of modes whose rates add up to at most `6`:
at most `22 * 10 ^ 93` for base rates between `0` and `1 / 16 + 6`. -/
theorem compensation_remainder_rate6 (s : Fin 6) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16 + 6) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ (2 * 32) ≤ 22 * 10 ^ 93 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  have h := remainderWeightAt_le (coefficientRows_remainder_rate6 s) hρ0 (by norm_num; linarith)
  rw [show ((22 * 10 ^ 93 : ℕ) : ℝ) = 22 * 10 ^ 93 by norm_num] at h
  exact h

/-- The remainder constant of the composite rule with `24` panels for the budgets `516` and
`22 * 10 ^ 93`: at most `2 ^ (-59)`. -/
theorem remainder_constant_rate6_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (22 * 10 ^ 93)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 59 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- For each entry, the sum of the row budgets weighted by `(322500 + 3927 (m + 1)) ^ 64` is at
most `77 * 10 ^ 94 · 2 ^ 128 · 40000 ^ 64`: the check of the budget of order `64` for
pairs of modes whose rates add up to at most `8`. -/
theorem coefficientRows_remainder_rate8 : ∀ s : Fin 6,
    remainderWeightNatAt 322500 (coefficientRows s) ≤ 77 * 10 ^ 94 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- **The budget of order `64`** of the November `Q` for
pairs of modes whose rates add up to at most `8`:
at most `77 * 10 ^ 94` for base rates between `0` and `1 / 16 + 8`. -/
theorem compensation_remainder_rate8 (s : Fin 6) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16 + 8) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ (2 * 32) ≤ 77 * 10 ^ 94 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  have h := remainderWeightAt_le (coefficientRows_remainder_rate8 s) hρ0 (by norm_num; linarith)
  rw [show ((77 * 10 ^ 94 : ℕ) : ℝ) = 77 * 10 ^ 94 by norm_num] at h
  exact h

/-- The remainder constant of the composite rule with `24` panels for the budgets `516` and
`77 * 10 ^ 94`: at most `2 ^ (-54)`. -/
theorem remainder_constant_rate8_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (77 * 10 ^ 94)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 54 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- For each entry, the sum of the row budgets weighted by `(402500 + 3927 (m + 1)) ^ 64` is at
most `23 * 10 ^ 96 · 2 ^ 128 · 40000 ^ 64`: the check of the budget of order `64` for
pairs of modes whose rates add up to at most `10`. -/
theorem coefficientRows_remainder_rate10 : ∀ s : Fin 6,
    remainderWeightNatAt 402500 (coefficientRows s) ≤ 23 * 10 ^ 96 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- **The budget of order `64`** of the November `Q` for
pairs of modes whose rates add up to at most `10`:
at most `23 * 10 ^ 96` for base rates between `0` and `1 / 16 + 10`. -/
theorem compensation_remainder_rate10 (s : Fin 6) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16 + 10) :
    ∑ m : Fin 300, (∑ n : Fin 150, |compensation.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ (2 * 32) ≤ 23 * 10 ^ 96 := by
  rw [rowsOf_compensation.sum_abs_mul_pow_eq]
  have h := remainderWeightAt_le (coefficientRows_remainder_rate10 s) hρ0 (by norm_num; linarith)
  rw [show ((23 * 10 ^ 96 : ℕ) : ℝ) = 23 * 10 ^ 96 by norm_num] at h
  exact h

/-- The remainder constant of the composite rule with `24` panels for the budgets `516` and
`23 * 10 ^ 96`: at most `2 ^ (-49)`. -/
theorem remainder_constant_rate10_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (23 * 10 ^ 96)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 49 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

end NavierStokes.Nonuniqueness.Exact.November
