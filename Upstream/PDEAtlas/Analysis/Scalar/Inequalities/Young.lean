/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Positivity

/-!
# Young's inequality with the exponents `4` and `4/3`, without real powers

## Motivation

An energy estimate often ends with a bound `z ≤ C x^{3/2} y^{3/2}` that has to be split as
`ε y² + C_ε x⁶`. Can the split be made without real powers, when the bound is known in the form
`z⁴ ≤ a b³`?

## The idea

Young's inequality `a^{1/4} b^{3/4} ≤ a/4 + 3b/4` is the inequality of the arithmetic and the
geometric mean for the four numbers `a, b, b, b`. In fourth powers it is the polynomial identity
`(a + 3b)⁴ - 256 a b³ = (a - b)² (a² + 14 a b + 81 b²)`.

## Main results

* `PDE.Analysis.le_of_pow_four_le_mul_pow_three` (scope: all real `z`, all nonnegative real
  `a`, `b`): if `z⁴ ≤ a b³`, then `z ≤ a/4 + 3b/4`.

## Relations

`PDE.Analysis.mul_cube_mul_le_pow_four_add` of PDEAtlas is the same mean inequality for numbers
that are given as fourth powers. Here the numbers `a`, `b` are arbitrary and no root is taken.

## What stays open

Other pairs of conjugate exponents.
-/

@[expose] public section

namespace PDE.Analysis

/-- **Young's inequality with the exponents `4` and `4/3`, without real powers**: if
`z⁴ ≤ a b³` for nonnegative `a` and `b`, then `z ≤ a/4 + 3b/4`. -/
theorem le_of_pow_four_le_mul_pow_three {z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : z ^ 4 ≤ a * b ^ 3) : z ≤ a / 4 + 3 * b / 4 := by
  have h2 : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 14 * a * b + 81 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have h3 : (a / 4 + 3 * b / 4) ^ 4 =
      a * b ^ 3 + (a - b) ^ 2 * (a ^ 2 + 14 * a * b + 81 * b ^ 2) / 256 := by ring
  have h1 : a * b ^ 3 ≤ (a / 4 + 3 * b / 4) ^ 4 := by
    rw [h3]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h.trans h1)

end PDE.Analysis
