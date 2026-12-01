/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums
public import Mathlib.Analysis.Real.Sqrt

/-!
# A weighted finite sum of products with square roots

## Motivation

The error of a quadrature of a pairing at a node is a product `u √x` of the error `u` of one
field and the size `√x` of the other. A rule adds these errors over its nodes with weights
`m ≥ 0`. Which bound of `∑ m u √x` follows when only the two weighted sums `∑ m u²` and `∑ m x`
are known?

## The idea

The inequality of Cauchy and Schwarz for the weights `m` and the two sequences `u` and `√x`
gives `|∑ m u √x| ≤ (∑ m u²)^(1/2) (∑ m x)^(1/2)`, because `(√x)² = x` for `x ≥ 0`. Bounds `A²`
and `X` of the two sums give `A √X`.

## Main results

Both for all finite sets, all weights `m ≥ 0`, all real `u`, all `x ≥ 0` on the set, all
`A ≥ 0` and `X` with `∑ m u² ≤ A²` and `∑ m x ≤ X` (scope: all).

* `abs_sum_mul_mul_sqrt_le_mul_sqrt`: `|∑ m u √x| ≤ A √X`.
* `sum_mul_mul_sqrt_le_mul_sqrt`: its upper half, `∑ m u √x ≤ A √X`.

## Relations

The first is `abs_sum_mul_mul_le_of_sum_mul_sq_le`
(`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`) for the sequences `u` and `√x`.
BlowupZoo's `Ball.sum_mul_sqrt_le` (`NavierStokes/Nonuniqueness/Ball/QGram/NodeFieldError.lean`)
is the case `u = 1`, `A = √(∑ m)`, `X = ∑ m x` of the upper half; the link is an `example` of
`NavierStokes/Nonuniqueness/Exact/BallRule/PanelRule.lean`, which uses the upper half for the
nodes of a radial rule, with an error `u` that depends on the node.

## What stays open

The statements are for real numbers.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

/-- **A weighted sum of products with square roots, in absolute value.** For a finite set `s`,
weights `m ≥ 0` on `s`, real numbers `u`, numbers `x ≥ 0` on `s`, and `A ≥ 0` with
`∑ m u² ≤ A²` and `∑ m x ≤ X`, `|∑ m u √x| ≤ A √X`. It is the inequality of Cauchy and Schwarz
for the weights `m` and the sequences `u` and `√x`, whose squares are `x`. -/
theorem abs_sum_mul_mul_sqrt_le_mul_sqrt {ι : Type*} (s : Finset ι) {m u x : ι → ℝ} {A X : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hx : ∀ i ∈ s, 0 ≤ x i) (hA : 0 ≤ A)
    (hu : ∑ i ∈ s, m i * u i ^ 2 ≤ A ^ 2) (hX : ∑ i ∈ s, m i * x i ≤ X) :
    |∑ i ∈ s, m i * (u i * √(x i))| ≤ A * √X := by
  have hsum : ∑ i ∈ s, m i * √(x i) ^ 2 = ∑ i ∈ s, m i * x i :=
    sum_congr rfl fun i hi ↦ by rw [Real.sq_sqrt (hx i hi)]
  have hX0 : 0 ≤ X := (sum_nonneg fun i hi ↦ mul_nonneg (hm i hi) (hx i hi)).trans hX
  have hsq : ∑ i ∈ s, m i * √(x i) ^ 2 ≤ √X ^ 2 := by
    rw [hsum, Real.sq_sqrt hX0]
    exact hX
  exact abs_sum_mul_mul_le_of_sum_mul_sq_le s hm hA (Real.sqrt_nonneg X) hu hsq

/-- **A weighted sum of products with square roots.** For a finite set `s`, weights `m ≥ 0` on
`s`, real numbers `u`, numbers `x ≥ 0` on `s`, and `A ≥ 0` with `∑ m u² ≤ A²` and `∑ m x ≤ X`,
`∑ m u √x ≤ A √X`. It is the upper half of `abs_sum_mul_mul_sqrt_le_mul_sqrt`. -/
theorem sum_mul_mul_sqrt_le_mul_sqrt {ι : Type*} (s : Finset ι) {m u x : ι → ℝ} {A X : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hx : ∀ i ∈ s, 0 ≤ x i) (hA : 0 ≤ A)
    (hu : ∑ i ∈ s, m i * u i ^ 2 ≤ A ^ 2) (hX : ∑ i ∈ s, m i * x i ≤ X) :
    ∑ i ∈ s, m i * (u i * √(x i)) ≤ A * √X :=
  (le_abs_self _).trans (abs_sum_mul_mul_sqrt_le_mul_sqrt s hm hx hA hu hX)

end PDE.Analysis
