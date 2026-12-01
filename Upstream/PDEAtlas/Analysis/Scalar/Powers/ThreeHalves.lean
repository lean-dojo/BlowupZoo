/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Scalar.Powers.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The power `r ^ (3/2)`: product form and derivative

## Motivation

Radial profiles such as `J_{l+1/2}(r) / r^(3/2)` are differentiated and compared with profiles
written with `√r`. Which two facts about `r ^ (3/2)` does this take?

## The idea

`r ^ (3/2) = (√r)³ = r √r` for `r ≥ 0`, and the derivative at `r > 0` is `(3/2) √r`, the power
rule with exponent `1/2`.

## Main results

Both hold for all real `r` in the stated range (scope: all).

* `rpow_three_halves_eq_mul_sqrt`: `r ^ (3/2) = r √r` for `r ≥ 0`.
* `hasDerivAt_rpow_three_halves`: the derivative of `r ^ (3/2)` at `r > 0` is `(3/2) √r`.

## Relations

`rpow_three_halves_eq_mul_sqrt` is one rewrite from `rpow_three_halves_eq_sqrt_pow_of_nonneg` of
`PDE.Analysis.Scalar.Powers.Basic`. `NavierStokes.Nonuniqueness.Exact.Ball.hasDerivAt_jTilde`
uses both.

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

/-- `r ^ (3/2) = r √r` for `r ≥ 0`. -/
theorem rpow_three_halves_eq_mul_sqrt {r : ℝ} (hr : 0 ≤ r) : r ^ (3 / 2 : ℝ) = r * √r := by
  rw [rpow_three_halves_eq_sqrt_pow_of_nonneg hr, pow_succ, Real.sq_sqrt hr]

/-- The derivative of `r ^ (3/2)` at `r > 0` is `(3/2) √r`. -/
theorem hasDerivAt_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (3 / 2 * √r) r := by
  convert Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hr.ne') using 1
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

end PDE.Analysis
