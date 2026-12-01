/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowProgram

/-!
# The distance of an integer row from a multiple of an exact row, for the real row

## Motivation

The statements about the rows of the row program of the operator part of (4.77) of
arXiv:2509.25116v3 (p. 43) bound the integers over their grid against a multiple `a x` of the
exact row (`a = B.scale ^ 2` for the velocity rows, `a = B.scale` for the pressure rows). The
bound of one mesh row, `polar_program_row_le`, asks for the distance of the real row
`scaledRow a g c`, the integers over `a 2 ^ g`, from the exact row `x` itself. What is that
distance?

## The idea

Divide by `a > 0`: `c q / (a 2 ^ g) - x q = (c q / 2 ^ g - a x q) / a`, in every slot, so the
sum of the absolute differences is divided by `a`.

## Main results

* `sum_abs_scaledRow_sub_le` (scope: all integer rows, all real rows, all `a > 0`, all grids):
  if `∑_q |c q / 2 ^ g - a x q| ≤ E` then `∑_q |scaledRow a g c q - x q| ≤ E / a`.

## Relations

`scaledRow`, `polar_program_row_le` (`Exact/InverseResidual/OperatorRowProgram.lean`, whose
hypotheses `hx`, `hy0`, `hy1` are of this form). The hypothesis is the conclusion of
`OperatorKernel.sum_abs_velRow_zero_sub_le`, `sum_abs_velRow_one_sub_le`,
`sum_abs_velRow_two_sub_le` (`Exact/InverseResidual/OperatorRowNear.lean`, with
`a = B.scale ^ 2` and `g = 222`) and of `sum_abs_evPressRow0_sub_le`,
`sum_abs_evPressRow1_sub_le` (`Exact/InverseResidual/OperatorPressNear.lean`, with
`a = B.scale`).

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset

/-- **The real row of an integer row near a multiple of an exact row is near the exact row.**
For `a > 0`: if the integers `c q` over `2 ^ g` are within `E` of `a x q` in the sum of the
absolute differences over `n` slots, then the real row `scaledRow a g c`, the integers over
`a 2 ^ g`, is within `E / a` of `x`. -/
theorem sum_abs_scaledRow_sub_le {a E : ℝ} {g n : ℕ} {c : ℕ → ℤ} {x : ℕ → ℝ} (ha : 0 < a)
    (h : ∑ q ∈ range n, |(c q : ℝ) / 2 ^ g - a * x q| ≤ E) :
    ∑ q ∈ range n, |scaledRow a g c q - x q| ≤ E / a := by
  have e : ∀ q, |scaledRow a g c q - x q| = |(c q : ℝ) / 2 ^ g - a * x q| / a := fun q ↦ by
    have h0 : scaledRow a g c q = (c q : ℝ) / 2 ^ g / a := by
      change (c q : ℝ) / (a * 2 ^ g) = _
      exact div_mul_eq_div_div_swap _ _ _
    have h1 : scaledRow a g c q - x q = ((c q : ℝ) / 2 ^ g - a * x q) / a := by
      rw [h0, sub_div, mul_div_cancel_left₀ (x q) ha.ne']
    rw [h1, abs_div, abs_of_pos ha]
  refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ e q) ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h ha.le

end NavierStokes.Nonuniqueness.Exact.InverseResidual
