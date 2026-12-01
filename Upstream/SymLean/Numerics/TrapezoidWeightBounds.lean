/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.SinWeightBounds

/-!
# The trapezoid weights of the quarter period between two rational numbers

## Motivation

`quarterTrapezoidWeight_le` bounds a trapezoid weight of the quarter period from above with
`π < 3.141593`, a relative error of `1.1e-7`. A sum of weighted terms that cancel to many digits
needs both sides and more digits. What is the weight exactly, and between which rational numbers
does it lie?

## The idea

The weight of the node `j` is `π / (2N)` times the trapezoid factor, `1/2` at the two ends and
`1` inside. So it is `π d_j / (4N)` with the natural number `d_j = trapezoidDouble N j`, `1` or
`2`, and Mathlib's twenty decimals of `π` give both sides.

## Main results

* `quarterTrapezoidWeight_eq_pi_mul` (scope: all `N`, all nodes): the weight is `π d_j / (4N)`.
* `quarterTrapezoidWeight_mem` (scope: all `N`, all nodes): the weight lies between
  `3.14159265358979323846 d_j / (4N)` and `3.14159265358979323847 d_j / (4N)`.

## Relations

Uses `CAS.Analysis.quarterTrapezoidWeight`, `CAS.Numerics.trapezoidDouble`, `trapezoidDouble_eq`
(`CAS/Numerics/SinWeightBounds.lean`) and Mathlib's `Real.pi_gt_d20`, `Real.pi_lt_d20`.
`quarterTrapezoidWeight_le` of `SinWeightBounds.lean` is the upper side with six decimals. This
module belongs in SymLean, next to it.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open CAS.Analysis

/-- **The trapezoid weight of a node is `π d / (4N)`** with `d = trapezoidDouble N j`, `1` at the
two end nodes and `2` inside. For every `N` and every node. -/
theorem quarterTrapezoidWeight_eq_pi_mul (N j : ℕ) :
    quarterTrapezoidWeight N j = Real.pi * (trapezoidDouble N j : ℝ) / (4 * N) := by
  rw [quarterTrapezoidWeight, trapezoidDouble_eq]
  ring

/-- **The trapezoid weight of a node between two rational numbers**, from the twenty decimals of
`π`: `3.14159265358979323846 d / (4N) ≤ quarterTrapezoidWeight N j ≤
3.14159265358979323847 d / (4N)` with `d = trapezoidDouble N j`. For every `N` and every node. -/
theorem quarterTrapezoidWeight_mem (N j : ℕ) :
    3.14159265358979323846 * (trapezoidDouble N j : ℝ) / (4 * N) ≤ quarterTrapezoidWeight N j ∧
      quarterTrapezoidWeight N j ≤
        3.14159265358979323847 * (trapezoidDouble N j : ℝ) / (4 * N) := by
  have ht : (0 : ℝ) ≤ trapezoidDouble N j := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ 4 * N := by positivity
  rw [quarterTrapezoidWeight_eq_pi_mul]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_gt_d20.le ht) hN,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_lt_d20.le ht) hN⟩

end CAS.Numerics
