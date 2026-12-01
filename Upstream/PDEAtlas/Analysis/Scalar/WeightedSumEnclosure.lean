/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Scalar.Sums

/-!
# A weighted sum of numbers that are known within errors

## Motivation

A certificate often knows each of finitely many real numbers `y i` only within an error `δ i`
of a computed number `x i`, and needs a weighted sum `∑ c i * y i` whose weights have both
signs. How far is that sum from the computed sum `∑ c i * x i`?

## The idea

The difference of the two sums is `∑ c i * (y i - x i)`, and the term `i` is at most
`|c i| * δ i` in absolute value. The errors may differ from index to index, and nothing is
asked of the signs of the weights.

## Main results

* `abs_sum_mul_sub_sum_mul_le_sum_abs_mul` (scope: all finite sets of any index type, all real
  weights, numbers and errors): if `|y i - x i| ≤ δ i` on the set, then
  `|∑ c i * y i - ∑ c i * x i| ≤ ∑ |c i| * δ i`.

## Relations

Mathlib's `Finset.abs_sum_le_sum_abs`. Mathlib's `dist_sum_sum_le_of_le` is the statement
without weights, for sums in a seminormed commutative group; the lemma here has the weights,
with their absolute values on the right. The lemma belongs in PDEAtlas's
`PDE/Analysis/Scalar/Sums.lean`. PDEAtlas's `PDE.Analysis.Approximation.abs_sum_mul_le`
(`PDE/Analysis/Approximation/LagrangeBounds.lean`) is the case `x = 0` with one error for all
indices. The staged `PDE.Analysis.integral_norm_sq_sub_sum_smul_le`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/CombinationDistance.lean`) uses the lower half
for the pairings of a function with a finite family. The staged
`abs_sum_sum_mul_mul_le_of_abs_le` (`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`) is
the form for a double sum with one bound for all entries. BlowupZoo's
`NavierStokes.Nonuniqueness.Ball.abs_sum_mul_sub_sum_mul_le`
(`NavierStokes/Nonuniqueness/Ball/QGram/TableRounding.lean`) is the case of an initial segment
of the natural numbers and one error for all indices; the link is an `example` in
`NavierStokes/Nonuniqueness/ExactCert/AuxSolve/BallPairingRule.lean`, which uses the lemma for
the weighted sum of 25 pairings.

## What stays open

The two one-sided bounds are not stated; they are the two halves of the absolute value. The
case `PDE.Analysis.Approximation.abs_sum_mul_le` is not derived from the lemma in Lean: this
module does not import `LagrangeBounds.lean`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- **A weighted sum of numbers known within errors.** On a finite set `s` let every `y i` be
within `δ i` of `x i`. Then for all real weights `c i` the weighted sum of the `y i` is within
`∑ |c i| * δ i` of the weighted sum of the `x i`. -/
theorem abs_sum_mul_sub_sum_mul_le_sum_abs_mul {ι : Type*} (s : Finset ι) {c x y δ : ι → ℝ}
    (h : ∀ i ∈ s, |y i - x i| ≤ δ i) :
    |∑ i ∈ s, c i * y i - ∑ i ∈ s, c i * x i| ≤ ∑ i ∈ s, |c i| * δ i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

end PDE.Analysis
