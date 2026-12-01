/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes

/-!
# A bound of the moments of the quarter sine rule

## Motivation

The sine rule on `[0, π/2]` gives the Gram numbers of trigonometric modes as sums and
differences of the moments `quarterSinMoment k = 1/(1 - 4k²)`
(`sum_quarterSinWeight_mul_trigMode_mul_trigMode`). A bound of a finite sum of such Gram
numbers needs a bound of the moments. How large is a moment?

## The idea

The moment is `1` at `k = 0`. For `k ≥ 1` the denominator `1 - 4k²` is at most `-3`, so the
moment is negative and its absolute value is at most `1/3`. In both cases it is at most `1`.

## Main results

* `abs_quarterSinMoment_le_one` (scope: all `k`): `|quarterSinMoment k| ≤ 1`.

## Relations

`quarterSinMoment` is that of
`PDE/Analysis/SpecialFunctions/Trigonometric/QuarterSinModes.lean`. BlowupZoo uses the bound
for the constant of a row form of stored odd fields
(`NavierStokes/Nonuniqueness/Exact/OddFields/GradientRowConstant.lean`).

## What stays open

The sharper bound `1/3` for `k ≥ 1` and the sign of the moment are not stated.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- **The moments of the quarter sine rule are at most one in absolute value**: for every `k`,
`|1/(1 - 4k²)| ≤ 1`. The moment is `1` at `k = 0`, and for `k ≥ 1` the denominator is at most
`-3`. -/
theorem abs_quarterSinMoment_le_one (k : ℕ) : |quarterSinMoment k| ≤ 1 := by
  rw [quarterSinMoment]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [h1]
    have hneg : 1 - 4 * (k : ℝ) ^ 2 < 0 := by linarith [hsq]
    have hpos : (0 : ℝ) < -(1 - 4 * (k : ℝ) ^ 2) := by linarith [hsq]
    rw [abs_div, abs_one, abs_of_neg hneg, div_le_one hpos]
    linarith [hsq]

end PDE.Analysis
