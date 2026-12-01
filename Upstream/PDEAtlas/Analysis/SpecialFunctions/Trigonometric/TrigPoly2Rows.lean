/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Quotient
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Coefficients
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Multiplier
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineTableQuotientModes
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineQuotientModes

/-!
# The row in `θ` of a table at given modes in `β`

## Motivation

A table `p` in `(β, θ)` is, at a fixed `β`, a trigonometric polynomial in `θ`. A program that
integrates products of tables in `θ` in closed form, or that hands rows to a kernel, needs the
coefficients of that polynomial, and it knows the modes `cos (k β)`, `sin (k β)` only up to a
rounding. What are the coefficients as a function of the modes, how do the operators on tables
act on them, and how far apart are the rows at two sets of modes?

## The idea

`p.rowθ A j l` is the coefficient of the mode `(j, l)` in `θ` when the modes in `β` are replaced
by numbers `A i k`: a sum over the coefficients of `p` with `l` fixed. With the exact modes it
is PDEAtlas's `sectionθ`, so the value of the table is the trigonometric sum of the row. The
value with replaced modes `approxEval` is the sum of the row against the modes in `θ`, so
every identity of `approxEval` in which the modes in `θ` are free is an identity of rows: the
derivative in `β`, the quotients by `sin β` and by `cos β` and the products with `sin β` and
`cos β` act on the row by replacing the modes in `β` (`derivModes`, `divSinModes`,
`divCosModes`, `mulModes`). So one stored table gives the rows of all its derivatives, quotients
and products in `β`; no second table is needed. The row is linear in
the modes, which bounds the distance of two rows by the distance of the modes.

## Main results

All for every table over a field `R` with an algebra map to `ℝ`, all modes and all indices
(scope: all).

* `rowθ`, `sectionθ_eq_rowθ`, `eval_eq_sum_rowθ`, `rowθ_eq_zero_of_lt`: the row, and the value
  of the table as its trigonometric sum.
* `approxEval_eq_sum_rowθ`, `approxEval_single_eq_rowθ`, `rowθ_eq_of_approxEval`: the value with
  replaced modes from the row, and rows from identities of that value.
* `rowθ_add`, `rowθ_smul`, `rowθ_neg`, `rowθ_sub`, `rowθ_resize`: the row is linear in the
  table, and padding keeps it.
* `rowθ_dβ`, `rowθ_divSinβ`, `rowθ_divCosβ`, `rowθ_divSinβOfCos`, `rowθ_cosβ_mul`,
  `rowθ_sinβ_mul`: the rows of `∂_β p`, `p / sin β`, `p / cos β`, `cos β · p`, `sin β · p` are
  the row of `p` at the modes `derivModes A`, `divSinModes A`, `divCosModes A`,
  `divSinOfCosModes Mβ A`, `mulModes 0 1 A`, `mulModes 1 1 A`.
* `rowθ_dθ`, `rowθ_divSinθ`: the operators in `θ` act on the row itself: the derivative
  exchanges the cosine and the sine slot with the factor `l` and a sign, the quotient by `sin θ`
  sums the sine slots against the quotient weights.
* `abs_rowθ_sub_le`: `|rowθ p A j l - rowθ p A' j l| ≤ ∑ |coefficient| · |A i k - A' i k|`.
* `cosLaurentRowθ`, `sinLaurentRowθ`, `eval_eq_laurentCos_add_laurentSin`,
  `isLaurentSymm_cosLaurentRowθ`, `isLaurentAnti_sinLaurentRowθ`: the row as two Laurent rows on
  a window `T ≥ Mθ`, a symmetric one for the cosines and an antisymmetric one for the sines,
  whose series add up to the value of the table.

## Relations

Uses PDEAtlas's `sectionθ`, `eval_eq_sum_sectionθ`, `approxEval`, `approxEval_eq_sum_range`,
`approxEval_dβ`, `approxEval_divSinβ`, `approxEval_cosβ_mul`, `approxEval_sinβ_mul`,
`approxEval_resize`, `approxEval_neg`, `approxEval_sub`, the staged `approxEval_divSinβOfCos`
(`CosineTableQuotientModes.lean`), `coeffN_dθ`, `coeffN_divSinθ`, `coeffN_add`, `coeffN_smul`,
`coeffN_eq_zero_of_le_θ`, `laurentCos`, `laurentSin`, `cosLaurent`, `sinLaurent` with
`laurentCos_cosLaurent`, `laurentSin_sinLaurent`, `laurentCos_sum`, `laurentSin_sum`
(`TrigLaurent.lean`), and the staged `approxEval_divCosβ` (`CosineQuotientModes.lean`).
BlowupZoo needs the rows for the tables of the residual of a stored field
(`NavierStokes/Nonuniqueness/Exact/Odd/ResidualTable.lean`), which are built from the velocity
tables by these operators and by products.

## What stays open

The row of a product of two tables is not stated here: its value is the product of the values
(`eval_mul`), and for the Laurent rows of the two factors the coefficients are a convolution
(PDEAtlas's `laurentCos_mul_laurentCos` and its three companions,
`TrigLaurentProduct.lean`). The products with `sin θ` and `cos θ` are such convolutions and are
not stated as rules of `rowθ`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- The coefficient of the mode `(j, l)` in `θ` of a table whose modes in `β` are replaced by
the numbers `A i k` (`i = 0` for the cosine, `i = 1` for the sine of the frequency `k`). -/
def rowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) : ℝ :=
  ∑ i, ∑ k ∈ range (Mβ + 1), algebraMap R ℝ (p.coeffN i j k l) * A i k

/-- With the exact modes at `β` the row is the section of the table at `β`. -/
theorem sectionθ_eq_rowθ (p : TrigPoly2 Mβ Mθ R) (β : ℝ) (j : Fin 2) (l : ℕ) :
    p.sectionθ β j l = p.rowθ (trigModes β) j l :=
  rfl

/-- **The value of a table is the trigonometric sum of its row** at the exact modes in `β`. -/
theorem eval_eq_sum_rowθ (p : TrigPoly2 Mβ Mθ R) (β θ : ℝ) :
    p.eval β θ = ∑ l ∈ range (Mθ + 1),
      (p.rowθ (trigModes β) 0 l * Real.cos (l * θ) + p.rowθ (trigModes β) 1 l * Real.sin (l * θ)) :=
  p.eval_eq_sum_sectionθ β θ

/-- The row vanishes past the degree in `θ`. -/
theorem rowθ_eq_zero_of_lt (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) {l : ℕ}
    (hl : Mθ < l) : p.rowθ A j l = 0 := by
  simp only [rowθ, coeffN_eq_zero_of_le_θ p _ j _ (show Mθ + 1 ≤ l by omega), _root_.map_zero,
    zero_mul, sum_const_zero]

/-- **The value with replaced modes is the sum of the row against the modes in `θ`.** -/
theorem approxEval_eq_sum_rowθ (p : TrigPoly2 Mβ Mθ R) (A B : Fin 2 → ℕ → ℝ) :
    p.approxEval A B = ∑ j, ∑ l ∈ range (Mθ + 1), p.rowθ A j l * B j l := by
  rw [approxEval_eq_sum_range, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [rowθ, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [sum_comm]

/-- **An entry of the row is a value with replaced modes**: at the modes in `θ` that are `1` at
`(j, l)` and `0` elsewhere, for every `l` (past the degree both sides are zero). -/
theorem approxEval_single_eq_rowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2)
    (l : ℕ) : (p.approxEval A fun j' l' ↦ if j' = j ∧ l' = l then 1 else 0) = p.rowθ A j l := by
  rw [approxEval_eq_sum_rowθ]
  by_cases hl : l ≤ Mθ
  · rw [sum_eq_single j, sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [hl']
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
    · intro j' _ hj'
      refine sum_eq_zero fun l' _ ↦ ?_
      simp [hj']
    · intro h
      exact absurd (mem_univ j) h
  · rw [rowθ_eq_zero_of_lt p A j (by omega)]
    refine sum_eq_zero fun j' _ ↦ sum_eq_zero fun l' hl' ↦ ?_
    have hne : l' ≠ l := by
      have := mem_range.mp hl'
      omega
    simp [hne]

/-- **Rows from an identity of the value with replaced modes.** If two tables, of any degrees,
have the same value with replaced modes for all modes in `θ`, at the modes `A` and `A'` in `β`,
then their rows at `A` and `A'` are equal. -/
theorem rowθ_eq_of_approxEval {Nβ Nθ : ℕ} {q : TrigPoly2 Nβ Nθ R} {p : TrigPoly2 Mβ Mθ R}
    {A A' : Fin 2 → ℕ → ℝ} (h : ∀ B, q.approxEval A B = p.approxEval A' B) (j : Fin 2) (l : ℕ) :
    q.rowθ A j l = p.rowθ A' j l := by
  rw [← approxEval_single_eq_rowθ q A j l, ← approxEval_single_eq_rowθ p A' j l, h]

/-- The row of a sum of two tables is the sum of the rows. -/
theorem rowθ_add (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (p + q).rowθ A j l = p.rowθ A j l + q.rowθ A j l := by
  simp only [rowθ, coeffN_add, _root_.map_add, add_mul, sum_add_distrib]

/-- The row of a multiple of a table is the multiple of the row. -/
theorem rowθ_smul (c : R) (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (c • p).rowθ A j l = algebraMap R ℝ c * p.rowθ A j l := by
  simp only [rowθ, coeffN_smul, _root_.map_mul, mul_sum, mul_assoc]

/-- **The row of the derivative in `β`** is the row of the table at the modes `derivModes A`. -/
theorem rowθ_dβ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    p.dβ.rowθ A j l = p.rowθ (derivModes A) j l :=
  rowθ_eq_of_approxEval (approxEval_dβ p A) j l

/-- **The row of the quotient by `sin β`** is the row of the table at the modes
`divSinModes A`. -/
theorem rowθ_divSinβ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (divSinβ p).rowθ A j l = p.rowθ (divSinModes A) j l :=
  rowθ_eq_of_approxEval (approxEval_divSinβ p A) j l

/-- **The row of the quotient by `cos β`** is the row of the table at the modes
`divCosModes A`. -/
theorem rowθ_divCosβ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (divCosβ p).rowθ A j l = p.rowθ (divCosModes A) j l :=
  rowθ_eq_of_approxEval (approxEval_divCosβ p A) j l

/-- The row of the negative of a table is the negative of the row. -/
theorem rowθ_neg (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (-p).rowθ A j l = -p.rowθ A j l := by
  rw [← approxEval_single_eq_rowθ, approxEval_neg, approxEval_single_eq_rowθ]

/-- The row of a difference of two tables is the difference of the rows. -/
theorem rowθ_sub (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (p - q).rowθ A j l = p.rowθ A j l - q.rowθ A j l := by
  rw [← approxEval_single_eq_rowθ, approxEval_sub, approxEval_single_eq_rowθ,
    approxEval_single_eq_rowθ]

/-- Padding a table to larger degrees keeps its row. -/
theorem rowθ_resize {Nβ Nθ : ℕ} (p : TrigPoly2 Mβ Mθ R) (h₁ : Mβ ≤ Nβ) (h₂ : Mθ ≤ Nθ)
    (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    (p.resize : TrigPoly2 Nβ Nθ R).rowθ A j l = p.rowθ A j l :=
  rowθ_eq_of_approxEval (approxEval_resize p h₁ h₂ A) j l

/-- **The row of `cos β · p`** is the row of `p` at the modes `mulModes 0 1 A`. -/
theorem rowθ_cosβ_mul (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    ((cosβ : TrigPoly2 1 0 R).mul p).rowθ A j l = p.rowθ (mulModes 0 1 A) j l :=
  rowθ_eq_of_approxEval (approxEval_cosβ_mul p A) j l

/-- **The row of `sin β · p`** is the row of `p` at the modes `mulModes 1 1 A`. -/
theorem rowθ_sinβ_mul (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    ((sinβ : TrigPoly2 1 0 R).mul p).rowθ A j l = p.rowθ (mulModes 1 1 A) j l :=
  rowθ_eq_of_approxEval (approxEval_sinβ_mul p A) j l

/-- **The row of the quotient by `sin β` of a table of cosines in `β`** is the row of the table
at the modes `divSinOfCosModes Mβ A`, for a degree of at least one in `β`. -/
theorem rowθ_divSinβOfCos (p : TrigPoly2 Mβ Mθ R) (hMβ : 1 ≤ Mβ) (A : Fin 2 → ℕ → ℝ)
    (j : Fin 2) (l : ℕ) :
    (divSinβOfCos p).rowθ A j l = p.rowθ (divSinOfCosModes Mβ A) j l :=
  rowθ_eq_of_approxEval (approxEval_divSinβOfCos p hMβ A) j l

/-- **The row of the quotient by `sin θ`**: its cosine slot at the frequency `n` is the sum of
the sine slots of the table against the quotient weights, and its sine slot is zero. Here the
operator acts on the row itself; the modes in `β` stay. -/
theorem rowθ_divSinθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (n : ℕ) :
    (divSinθ p).rowθ A j n =
      if j = 0 then ∑ l ∈ range (Mθ + 1), (trigQuotientWeight n l : ℝ) * p.rowθ A 1 l else 0 := by
  simp only [rowθ, coeffN_divSinθ]
  split_ifs
  · simp only [_root_.map_sum, _root_.map_mul, map_intCast, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  · simp only [_root_.map_zero, zero_mul, sum_const_zero]

/-- **The row of the derivative in `θ`**: the cosine slot of `∂_θ p` at the frequency `l` is `l`
times the sine slot of `p`, and its sine slot is `-l` times the cosine slot of `p`. -/
theorem rowθ_dθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    p.dθ.rowθ A j l = (l : ℝ) * (if j = 0 then p.rowθ A 1 l else -p.rowθ A 0 l) := by
  simp only [rowθ, coeffN_dθ, _root_.map_mul, map_natCast]
  split_ifs
  · simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring
  · simp only [_root_.map_neg, mul_neg, neg_mul, sum_neg_distrib, mul_sum, neg_inj]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- **The distance of two rows of one table**: the row is linear in the modes in `β`, so
`|rowθ p A j l - rowθ p A' j l| ≤ ∑_{i, k} |p_{i j k l}| · |A i k - A' i k|`. With `A` the exact
modes and `A'` stored ones this is the error of a row computed from stored modes. -/
theorem abs_rowθ_sub_le (p : TrigPoly2 Mβ Mθ R) (A A' : Fin 2 → ℕ → ℝ) (j : Fin 2) (l : ℕ) :
    |p.rowθ A j l - p.rowθ A' j l| ≤
      ∑ i, ∑ k ∈ range (Mβ + 1), |algebraMap R ℝ (p.coeffN i j k l)| * |A i k - A' i k| := by
  simp only [rowθ, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]

/-! ### The row as two Laurent rows -/

/-- The symmetric Laurent row on the window `T` of the cosine part of the row: the coefficient
of the frequency `l` goes, halved, to the slots `T + l` and `T - l`. -/
def cosLaurentRowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T : ℕ) (i : ℕ) : ℝ :=
  ∑ l ∈ range (Mθ + 1), cosLaurent T l (p.rowθ A 0 l) i

/-- The antisymmetric Laurent row on the window `T` of the sine part of the row. -/
def sinLaurentRowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T : ℕ) (i : ℕ) : ℝ :=
  ∑ l ∈ range (Mθ + 1), sinLaurent T l (p.rowθ A 1 l) i

/-- **The value of a table from its two Laurent rows**: for every window `T ≥ Mθ`,
`p.eval β θ` is the cosine series of `cosLaurentRowθ` plus the sine series of `sinLaurentRowθ`
at the exact modes in `β`. In this form the row of a product of two tables is a convolution
(`laurentCos_mul_laurentCos` and its companions). -/
theorem eval_eq_laurentCos_add_laurentSin (p : TrigPoly2 Mβ Mθ R) {T : ℕ} (hT : Mθ ≤ T)
    (β θ : ℝ) :
    p.eval β θ = laurentCos T (p.cosLaurentRowθ (trigModes β) T) θ +
      laurentSin T (p.sinLaurentRowθ (trigModes β) T) θ := by
  rw [eval_eq_sum_rowθ, sum_add_distrib]
  congr 1
  · rw [show p.cosLaurentRowθ (trigModes β) T = fun i ↦ ∑ l ∈ range (Mθ + 1),
      cosLaurent T l (p.rowθ (trigModes β) 0 l) i from rfl, laurentCos_sum]
    exact sum_congr rfl fun l hl ↦
      (laurentCos_cosLaurent (by have := mem_range.mp hl; omega) _ θ).symm
  · rw [show p.sinLaurentRowθ (trigModes β) T = fun i ↦ ∑ l ∈ range (Mθ + 1),
      sinLaurent T l (p.rowθ (trigModes β) 1 l) i from rfl, laurentSin_sum]
    exact sum_congr rfl fun l hl ↦
      (laurentSin_sinLaurent (by have := mem_range.mp hl; omega) _ θ).symm

/-- The Laurent row of the cosine part is symmetric. -/
theorem isLaurentSymm_cosLaurentRowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T : ℕ) :
    IsLaurentSymm T (p.cosLaurentRowθ A T) :=
  isLaurentSymm_sum _ fun l _ ↦ isLaurentSymm_cosLaurent T l _

/-- The Laurent row of the sine part is antisymmetric. -/
theorem isLaurentAnti_sinLaurentRowθ (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T : ℕ) :
    IsLaurentAnti T (p.sinLaurentRowθ A T) :=
  isLaurentAnti_sum _ fun l _ ↦ isLaurentAnti_sinLaurent T l _

end PDE.Analysis.TrigPoly2
