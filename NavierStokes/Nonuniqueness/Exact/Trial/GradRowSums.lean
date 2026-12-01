/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import NavierStokes.Nonuniqueness.Exact.Trial.GradWeights

/-!
# The sum over the rows of the gradient rule against the stored values

## Motivation

The kernel checks every `β` row `1 ≤ a ≤ 302` of the gradient rule on its own: the weighted
row Gram matrix of the gradients of `n` fields is within `2^r` of `2^r` times stored integers
(`rowPartialCheckOf` for `gradPartialOf`, `Exact/Trial/GradRowPrograms.lean`). What do the 302
checks say about the sum over the rows?

## The idea

The errors add: the sum of the 302 weighted row Gram matrices is within `302 · 2^r` of `2^r`
times the sum of the stored matrices, entry by entry. The real weights `gradOmega` of the rows
are `π / (606 · 2¹²⁸)` times the integer weights `gradRowWeight` at the rows `1` to `302` and
zero at the two end rows, so a row-weighted sum over the 304 nodes is that multiple of the sum
with the integer weights.

## Main results

* `gradRowSumOf`, `storedGradOf`: the summed row Gram matrix and the summed stored matrix.
* `abs_gradRowSumOf_sub_le` (scope: all numbers `n` of fields, all roundings `r`, all words,
  all rows, all columns, all stored values that pass the 302 checks): every entry of
  `gradRowSumOf` is within `302 · 2^r` of `2^r` times that of `storedGradOf`.
* `gradRowSumOf_form_le` (the same scope, all `c`): `cᵀ (gradRowSumOf) c ≤
  2^r (cᵀ G c + 302 n |c|²)` with the stored matrix `G`.
* `cast_gradRowWeight`, `gradOmega_nonneg`, `sum_gradOmega_mul_eq` (all words, all functions of
  the row): the integer weight as a real number, the sign of the weights, and the row-weighted
  sums.

## Relations

`gradPartialOf` is that of `Exact/Trial/GradRowPrograms.lean`, `rowPartialCheckOf` and
`abs_sub_le_of_rowPartialCheckOf` those of `Exact/Trial/MassRowPrograms.lean` and
`MassRows.lean`. The twin for the mass is `abs_rowSumOf_sub_le` (`Exact/Trial/MassFinal.lean`),
which adds 76 batches of four rows; `gradRowSumOf_form_le` and the mass statement
`rowSumOf_form_le` are the two cases of `form_le_of_abs_sub_stored_le` of that module.
`gradOmega` is that of `Exact/Trial/GradWeights.lean`; the twins of the last two statements for
the mass are level 8's `massOmega_nonneg` and `sum_massOmega_div_mul_eq_of`
(`Exact/Trial/MassFinal.lean`). `ExactCert/TrialGram/GradTotal.lean` applies the statements to
the 302 kernel checks and to the kernel-checked sum of the weights of the November data.
`Exact/Trial/GradFinal.lean` uses `gradRowSumOf_form_le`, `gradOmega_nonneg` and
`sum_gradOmega_mul_eq` for the bound of the gradient form.

## What stays open

Nothing here. The bound of the gradient form by the form of `gradRowSumOf` is
`sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf` with `sum_gradOmega_mul_form_add_div_eq`
(`Exact/Trial/GradFinal.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-- The row-weighted integer Gram matrix of the gradient over the rows `1 ≤ a ≤ 302` of the
gradient rule, for rows `X j s a` and columns `G m`. -/
def gradRowSumOf (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ a ∈ range 302, gradPartialOf lit X G (a + 1) i j

/-- The stored Gram matrix of the gradient of `n` fields: the sum over the rows `1 ≤ a ≤ 302` of
the signed slots of width `128` of the stored values, slot `n i + j`. -/
def storedGradOf (n : ℕ) (sums : ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ a ∈ range 302, signedSlot 128 (n * i + j) (sums (a + 1))

/-- **The summed row Gram matrix of the gradient against the stored matrix.** If every row
`1 ≤ a ≤ 302` passes its check, every entry of the row-weighted Gram matrix is within
`302 · 2^r` of `2^r` times the stored matrix. -/
theorem abs_gradRowSumOf_sub_le {n r lit : ℕ} {X : ℕ → ℕ → ℕ → ℕ} {G : ℕ → ℕ → ℕ}
    {sums : ℕ → ℕ}
    (h : ∀ a, 1 ≤ a → a ≤ 302 → rowPartialCheckOf n r (fun m ↦ signedSlot 128 m (sums a))
      (gradPartialOf lit X G a) = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    |gradRowSumOf lit X G i j - 2 ^ r * storedGradOf n sums i j| ≤ 302 * 2 ^ r := by
  rw [gradRowSumOf, storedGradOf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _a ∈ range 302, (2 : ℤ) ^ r := sum_le_sum fun a ha ↦
          abs_sub_le_of_rowPartialCheckOf
            (h (a + 1) (by omega) (by have := mem_range.mp ha; omega)) hi hj
    _ = 302 * 2 ^ r := by simp

/-- **The form of the summed row Gram matrix of the gradient against the stored matrix.** If the
302 rows pass their checks, `cᵀ (gradRowSumOf) c ≤ 2^r (cᵀ G c + 302 n |c|²)` with the stored
matrix `G`; the number `302 n` is given as a real number `m`. -/
theorem gradRowSumOf_form_le {n r lit : ℕ} {X : ℕ → ℕ → ℕ → ℕ} {G : ℕ → ℕ → ℕ} {sums : ℕ → ℕ}
    (h : ∀ a, 1 ≤ a → a ≤ 302 → rowPartialCheckOf n r (fun m ↦ signedSlot 128 m (sums a))
      (gradPartialOf lit X G a) = true)
    {m : ℝ} (hm : (n : ℝ) * 302 = m) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (gradRowSumOf lit X G i j : ℝ) ≤
      2 ^ r * (∑ i : Fin n, ∑ j : Fin n, (storedGradOf n sums i j : ℝ) * c i * c j +
        m * ∑ j, c j ^ 2) :=
  form_le_of_abs_sub_stored_le (N := 302)
    (fun i hi j hj ↦ by exact_mod_cast abs_gradRowSumOf_sub_le h hi hj) (by exact_mod_cast hm) c

/-- The integer row weight as a real number: `m (2⁶⁴ + m)` with `m = massTanWeight lit (2a)`. -/
theorem cast_gradRowWeight (lit a : ℕ) :
    (gradRowWeight lit a : ℝ) =
      (massTanWeight lit (2 * a) : ℝ) * (2 ^ 64 + (massTanWeight lit (2 * a) : ℝ)) := by
  unfold gradRowWeight
  rw [Nat.mul_eq, Nat.add_eq]
  push_cast
  ring

/-- The weights of the rows of the gradient rule are not negative. -/
theorem gradOmega_nonneg (lit : ℕ) (a : Fin 304) : 0 ≤ gradOmega lit a := by
  unfold gradOmega
  have := Real.pi_pos
  split_ifs <;> positivity

/-- **The row-weighted sums of the gradient rule.** The two end rows have weight zero, and the
row `1 ≤ a ≤ 302` has the weight `π / (606 · 2¹²⁸)` times the integer `gradRowWeight lit a`. -/
theorem sum_gradOmega_mul_eq (lit : ℕ) (Q : ℕ → ℝ) :
    ∑ a : Fin 304, gradOmega lit a * Q a =
      Real.pi / (606 * 2 ^ 128) *
        ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ) * Q (a + 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun a ↦ Real.pi / (606 * 2 ^ 128) *
      ((gradRowWeight lit (a + 1) : ℝ) * Q (a + 1))) 302]
  have h0 : gradOmega lit 0 = 0 := by simp [gradOmega]
  have h303 : gradOmega lit (Fin.succ (Fin.last 302)) = 0 := by simp [gradOmega]
  rw [h0, h303, zero_mul, zero_mul, zero_add, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hne : ¬ ((a : ℕ) + 1 = 0 ∨ (a : ℕ) + 1 = 303) := by
    have := a.isLt
    omega
  simp only [gradOmega, Fin.val_succ, Fin.val_castSucc, hne, ↓reduceIte, cast_gradRowWeight]
  ring

end NavierStokes.Nonuniqueness.FiniteRank
