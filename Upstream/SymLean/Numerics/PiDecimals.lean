/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `π` between its 20 decimals, as integers

## Motivation

Certificates that carry `π` in integer arithmetic multiply by `10^20` and use the two integers
`314159265358979323846` and `314159265358979323847`. Each of them then needs the same two
inequalities of real numbers. Which statement gives both at once?

## The idea

Mathlib has `3.14159265358979323846 < π < 3.14159265358979323847` (`Real.pi_gt_d20`,
`Real.pi_lt_d20`). Multiplied by `10^20` these are inequalities between `π · 10^20` and two
natural numbers.

## Main results

* `pi_mul_ten_pow_twenty_mem`: `314159265358979323846 ≤ π · 10^20 ≤ 314159265358979323847`.

## Relations

`Real.pi_gt_d20`, `Real.pi_lt_d20` (Mathlib). BlowupZoo uses it for the ends of the weights of
a quadrature rule on a period and for the factor `4π` of integrals in spherical coordinates.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- **`π · 10^20` between two consecutive integers**:
`314159265358979323846 ≤ π · 10^20 ≤ 314159265358979323847`, from the 20 decimals of Mathlib. -/
theorem pi_mul_ten_pow_twenty_mem :
    (314159265358979323846 : ℝ) ≤ Real.pi * 10 ^ 20 ∧
      Real.pi * 10 ^ 20 ≤ (314159265358979323847 : ℝ) :=
  ⟨calc (314159265358979323846 : ℝ) = 3.14159265358979323846 * 10 ^ 20 := by norm_num
      _ ≤ Real.pi * 10 ^ 20 := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (by positivity),
    calc Real.pi * 10 ^ 20 ≤ 3.14159265358979323847 * 10 ^ 20 :=
          mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (by positivity)
      _ = 314159265358979323847 := by norm_num⟩

end CAS.Numerics
