/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRows

/-!
# The weighted partial sums of the gradient rows as sums over the rows

## Motivation

The kernel program for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) adds the row Gram matrices of the `β` rows of a batch by a recursion on
the number of rows. Which sum over the rows is the result?

## The idea

The recursion adds, for each row of the batch, the weight of the row times its row Gram
matrix. So the result is the sum over the rows, by induction on the number of rows. For the
gradient programs each row contributes the row Gram matrix of the first triple plus `2²⁰`
times that of the second triple, with the weight of the trapezoid rule.

## Main results

* `FiniteRank.weightedRowPartialOf_eq_sum` (scope: all weights, rows, columns, all batches):
  the weighted partial sum is `∑_{m < cnt} wt(a₀ + m) · rowGramOf (rows at a₀ + m)`. The mass
  statement `rowPartialOf_eq_sum` is the case of the weights `massRowWeight lit`; the link is
  an `example`.
* `OddFields.gradientPartialOf_eq_sum` (all tables, rules, data and batches): the partial sum
  of the gradient rows is `∑_{m < cnt} trapezoidRowWeight N (a₀ + m) · (rowGramOf (triple 0) +
  2²⁰ rowGramOf (triple 1))` at the row `a₀ + m`.

## Relations

Uses `weightedRowPartialOf`, `gradientPartialOf`, `gradientRowStage`, `gradientCol`,
`trapezoidRowWeight` (`Exact/OddFields/GradientPrograms.lean`), `rowGramOf`
(`Exact/Trial/MassRowPrograms.lean`) and `rowPartialOf_eq_sum` (`Exact/Trial/MassRows.lean`) for
the link. The summand is the matrix on the right of `rowFormFive_le_rowGramOf`
(`Exact/OddFields/GradientRowProgram.lean`) with `κ = 2²⁰`.
`GradientTotal.lean` uses `gradientPartialOf_eq_sum` to write the sum over the rows of a rule
as the sum of its batches (`gradientRowSum_eq_sum_gradientPartialOf`).

## What stays open

The weights `trapezoidRowWeight N` are compared with `quarterTrapezoidWeight N` in
`GradientRowFinal.lean` (`quarterTrapezoidWeight_eq_trapezoidRowWeight`), not here. The stored
values of the partial sums enter in `GradientTotal.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Finset

/-- **The weighted partial sum of the row Gram matrices is a sum over the rows**, for all
weights `wt`, rows `X`, columns `Mcol` and every batch `a₀ ≤ a < a₀ + cnt`:
`weightedRowPartialOf wt X Mcol a₀ cnt i j = ∑_{m < cnt} wt(a₀ + m) · rowGramOf (X at a₀ + m)`.
By induction on `cnt`; the recursion adds one row. -/
theorem weightedRowPartialOf_eq_sum (wt : ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt i j : ℕ) :
    weightedRowPartialOf wt X Mcol a₀ cnt i j = ∑ m ∈ range cnt,
      (wt (a₀ + m) : ℤ) * rowGramOf (fun j k ↦ X j k (a₀ + m)) Mcol i j := by
  induction cnt with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The mass statement `rowPartialOf_eq_sum` is `weightedRowPartialOf_eq_sum` for the weights
`massRowWeight lit`. The type is that of the mass theorem. -/
example : type_of% @rowPartialOf_eq_sum := by
  intro lit X Mcol a₀ cnt i j
  exact weightedRowPartialOf_eq_sum (massRowWeight lit) X Mcol a₀ cnt i j

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open Finset NavierStokes.Nonuniqueness.FiniteRank

/-- **The partial sum of the gradient rows is a sum over the rows**, for every table `T`, every
rule `N`, all data and every batch `a₀ ≤ a < a₀ + cnt`: `gradientPartialOf … a₀ cnt i j` is the
sum over `m < cnt` of `trapezoidRowWeight N (a₀ + m)` times the row Gram matrix of the first
triple of rounded rows at the row `a₀ + m` plus `2²⁰` times that of the second triple. It is
`weightedRowPartialOf_eq_sum` for the two triples. -/
theorem gradientPartialOf_eq_sum (T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r a₀ cnt i j : ℕ) :
    gradientPartialOf T N M lit rad sw w r a₀ cnt i j = ∑ m ∈ range cnt,
      (trapezoidRowWeight N (a₀ + m) : ℤ) *
        (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 0 j k (a₀ + m))
            (gradientCol T 0) i j +
          2 ^ 20 * rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 1 j k (a₀ + m))
            (gradientCol T 1) i j) := by
  rw [gradientPartialOf, weightedRowPartialOf_eq_sum, weightedRowPartialOf_eq_sum, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

end NavierStokes.Nonuniqueness.Exact.OddFields
