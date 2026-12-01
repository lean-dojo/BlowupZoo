/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstRowsCheck

/-!
# The norms of the stored rows of column 0 of the November eigenfunction

## Motivation

`EigenResidual.FirstScalars` bounds the ten numbers of column 0 by three norms of each family
of rows: the sums of `|ã_m|` with the weights `1`, `2m+1` and `(2m+1)²`, where `ã_m` is the
number of the row `m`. Which numbers bound these norms for the stored rows of the November
eigenfunction?

## The idea

The number of a row is an integer over `2^120`, so a norm with natural weights is a sum of
natural numbers over `2^120` (`sum_abs_firstData_mul`). The kernel adds the 300 and the 301
terms of each sum and compares the result with a literal.

## Main results

* `firstNormSum`, `sum_abs_firstData_mul`, `firstNorms_le` (scope: all rows of one slot, all
  natural weights): the integer norm, and the three norms of `FirstScalars` from bounds of
  three integer norms.
* `eigenA0_norms`, `eigenB0_norms` (one example, the November eigenfunction): the three norms
  of the 300 radial rows are at most `K / 2^120` with the three stated integers `K` (about
  `0.00142`, `0.0257` and `0.884`), and those of the 301 polar rows likewise (about `0.00646`,
  `0.221` and `11.36`).

## Relations

The conclusions are the hypotheses `hν₀`, `hν₁`, `hν₂` of
`abs_eigenExactVars_firstRadial_sub_le` and `abs_eigenExactVars_firstPolar_sub_le`
(`EigenResidual.FirstScalars`) for the rows `eigenA0` and `eigenB0`, next to
`eigenA0_firstRows` and `eigenB0_firstRows` (`EigenResidual.FirstRowsCheck`).
`CAS.Numerics.natSum_eq_sum` is SymLean's.

## What stays open

Nothing here. The distance of column 0 of the stored eigenpair from the rows (the hypothesis
`hdata` of the two theorems of `FirstScalars`) is in `EigenResidual.EigenArrays`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics Finset

/-- The integer norm of `n` rows of one slot of width 224 with the natural weights `w`: the sum
of the absolute values of the signed values times the weights. -/
def firstNormSum (n : ℕ) (rows w : ℕ → ℕ) : ℕ :=
  natSum n fun m ↦ (signedSlot 224 0 (rows m)).natAbs * w m

/-- The norm of the numbers of `n` rows with natural weights is the integer norm over `2^120`,
for all rows and weights. -/
theorem sum_abs_firstData_mul (n : ℕ) (rows w : ℕ → ℕ) :
    ∑ m ∈ range n, |firstData rows m| * (w m : ℝ) = (firstNormSum n rows w : ℝ) / 2 ^ 120 := by
  rw [firstNormSum, natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [firstData, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), Nat.cast_mul,
    Nat.cast_natAbs, Int.cast_abs]
  ring

/-- **The three norms of a family of rows from three integer norms.** If the integer norms of
`n` rows with the weights `1`, `2m+1` and `(2m+1)²` are at most `K₀`, `K₁`, `K₂`, then the
three norms of `EigenResidual.FirstScalars` are at most `K₀ / 2^120`, `K₁ / 2^120` and
`K₂ / 2^120`. -/
theorem firstNorms_le {n : ℕ} {rows : ℕ → ℕ} {K₀ K₁ K₂ : ℕ}
    (h₀ : firstNormSum n rows (fun _ ↦ 1) ≤ K₀)
    (h₁ : firstNormSum n rows (fun m ↦ 2 * m + 1) ≤ K₁)
    (h₂ : firstNormSum n rows (fun m ↦ (2 * m + 1) ^ 2) ≤ K₂) :
    ∑ m ∈ range n, |firstData rows m| ≤ (K₀ : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ≤ (K₁ : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (K₂ : ℝ) / 2 ^ 120 := by
  have e₀ : ∑ m ∈ range n, |firstData rows m| =
      (firstNormSum n rows (fun _ ↦ 1) : ℝ) / 2 ^ 120 := by
    rw [← sum_abs_firstData_mul]
    exact sum_congr rfl fun m _ ↦ by rw [Nat.cast_one, mul_one]
  have e₁ : ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) =
      (firstNormSum n rows (fun m ↦ 2 * m + 1) : ℝ) / 2 ^ 120 :=
    sum_abs_firstData_mul n rows fun m ↦ 2 * m + 1
  have e₂ : ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 =
      (firstNormSum n rows (fun m ↦ (2 * m + 1) ^ 2) : ℝ) / 2 ^ 120 := by
    rw [← sum_abs_firstData_mul]
    exact sum_congr rfl fun m _ ↦ by rw [Nat.cast_pow]
  have hD : (0 : ℝ) ≤ 2 ^ 120 := by positivity
  rw [e₀, e₁, e₂]
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀) hD,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) hD,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) hD⟩

/-- The three integer norms of the 300 radial rows of column 0, added by the kernel. -/
theorem eigenA0_normSums :
    firstNormSum 300 eigenA0 (fun _ ↦ 1) ≤ 1887153554803030198495681934196736 ∧
      firstNormSum 300 eigenA0 (fun m ↦ 2 * m + 1) ≤ 34118136393071592500138021991546880 ∧
      firstNormSum 300 eigenA0 (fun m ↦ (2 * m + 1) ^ 2) ≤
        1174903904723393938893015770651099136 := by
  cega

/-- The three integer norms of the 301 polar rows of column 0, added by the kernel. -/
theorem eigenB0_normSums :
    firstNormSum 301 eigenB0 (fun _ ↦ 1) ≤ 8592908966890665947054480395141120 ∧
      firstNormSum 301 eigenB0 (fun m ↦ 2 * m + 1) ≤ 293568176889165509256709408338116608 ∧
      firstNormSum 301 eigenB0 (fun m ↦ (2 * m + 1) ^ 2) ≤
        15097778880528286879161833791163662336 := by
  cega

/-- **The three norms of the radial rows of column 0 of the November eigenfunction**: the sums
of `|ã_m|` with the weights `1`, `2m+1`, `(2m+1)²` over the 300 rows `eigenA0` are at most
the stated integers over `2^120` (about `0.00142`, `0.0257` and `0.884`). -/
theorem eigenA0_norms :
    ∑ m ∈ range 300, |firstData eigenA0 m| ≤
        ((1887153554803030198495681934196736 : ℕ) : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range 300, |firstData eigenA0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤
        ((34118136393071592500138021991546880 : ℕ) : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range 300, |firstData eigenA0 m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
        ((1174903904723393938893015770651099136 : ℕ) : ℝ) / 2 ^ 120 :=
  firstNorms_le eigenA0_normSums.1 eigenA0_normSums.2.1 eigenA0_normSums.2.2

/-- **The three norms of the polar rows of column 0 of the November eigenfunction**: the sums
of `|b̃_m|` with the weights `1`, `2m+1`, `(2m+1)²` over the 301 rows `eigenB0` are at most
the stated integers over `2^120` (about `0.00646`, `0.221` and `11.36`). -/
theorem eigenB0_norms :
    ∑ m ∈ range 301, |firstData eigenB0 m| ≤
        ((8592908966890665947054480395141120 : ℕ) : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range 301, |firstData eigenB0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤
        ((293568176889165509256709408338116608 : ℕ) : ℝ) / 2 ^ 120 ∧
      ∑ m ∈ range 301, |firstData eigenB0 m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
        ((15097778880528286879161833791163662336 : ℕ) : ℝ) / 2 ^ 120 :=
  firstNorms_le eigenB0_normSums.1 eigenB0_normSums.2.1 eigenB0_normSums.2.2

end NavierStokes.Nonuniqueness.Exact.EigenResidual
