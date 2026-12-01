/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.MatrixRectangle
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bernstein

/-!
# A matrix of trigonometric tables on a rectangle with a grid

## Motivation

Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) bounds the eigenvalues of a
matrix on a rectangle from its values at the nodes of a grid and from the Frobenius norms of
its second derivatives. The matrices of the paper are given by tables of trigonometric
coefficients in two variables. Is a matrix of such tables covered by the statements for
matrices of trigonometric sums?

## The idea

A table `TrigPoly2 Mβ Mθ ℝ` evaluates to a trigonometric sum of frequency at most `Mβ` in the
first variable and at most `Mθ` in the second, and the tables `dβ (dβ p)` and `dθ (dθ p)`
evaluate to its pure second derivatives. So a matrix of tables, with the matrices of these
two tables, is a `TrigMatrix`.

## Main results

* `TrigPoly2.trigMatrix` (all matrices of tables with real coefficients, all degrees): the
  matrix of the values is a `TrigMatrix` with the matrices of the values of `dβ (dβ ·)` and
  `dθ (dθ ·)`.

## Relations

`TrigPoly2.eval_mem_trigSums_β`, `eval_mem_trigSums_θ` (`TrigPoly2Bernstein.lean`),
`TrigPoly2.hasDerivAt_eval_β`, `hasDerivAt_eval_θ` (PDEAtlas), `TrigMatrix`
(`MatrixRectangle.lean`). With it `TrigMatrix.le_dotProduct_mulVec_of_grid` and
`dotProduct_mulVec_le_of_grid` apply to a matrix of tables. BlowupZoo uses it for the frame
matrix of the velocity derivative of a candidate, outside the ball of (4.71).

## What stays open

Nothing here.
-/

@[expose] public section

namespace PDE.Analysis.TrigPoly2

open PDE.Analysis.Approximation

variable {ι : Type*} {Mβ Mθ : ℕ}

/-- **A matrix of trigonometric tables is a matrix of trigonometric sums**: the matrix of the
values of the tables `P i j` at `(β, θ)`, with the matrices of the values of `dβ (dβ (P i j))`
and `dθ (dθ (P i j))` as its pure second derivatives, and with the frequency bounds `Mβ` and
`Mθ`. -/
theorem trigMatrix (P : ι → ι → TrigPoly2 Mβ Mθ ℝ) :
    TrigMatrix (fun β θ ↦ Matrix.of fun i j ↦ (P i j).eval β θ)
      (fun β θ ↦ Matrix.of fun i j ↦ (dβ (dβ (P i j))).eval β θ)
      (fun β θ ↦ Matrix.of fun i j ↦ (dθ (dθ (P i j))).eval β θ) Mβ Mθ where
  nonneg₀ := Nat.cast_nonneg _
  nonneg₁ := Nat.cast_nonneg _
  mem₀ i j θ := eval_mem_trigSums_β (P i j) θ
  mem₁ i j β := eval_mem_trigSums_θ (P i j) β
  deriv₀ i j β θ := by
    have h1 : deriv (fun z ↦ (P i j).eval z θ) = fun z ↦ (dβ (P i j)).eval z θ :=
      funext fun z ↦ (hasDerivAt_eval_β (P i j) z θ).deriv
    change deriv (deriv fun z ↦ (P i j).eval z θ) β = _
    rw [h1]
    exact (hasDerivAt_eval_β (dβ (P i j)) β θ).deriv
  deriv₁ i j β θ := by
    have h1 : deriv (fun z ↦ (P i j).eval β z) = fun z ↦ (dθ (P i j)).eval β z :=
      funext fun z ↦ (hasDerivAt_eval_θ (P i j) β z).deriv
    change deriv (deriv fun z ↦ (P i j).eval β z) θ = _
    rw [h1]
    exact (hasDerivAt_eval_θ (dθ (P i j)) β θ).deriv
  memT i j β := eval_mem_trigSums_θ (dβ (dβ (P i j))) β
  memΘ i j θ := eval_mem_trigSums_β (dθ (dθ (P i j))) θ

end PDE.Analysis.TrigPoly2
