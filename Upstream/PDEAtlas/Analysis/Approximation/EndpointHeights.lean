module

public import PDE.Analysis.Calculus.CoordinatePaths

/-!
# Two endpoint heights on a nearby pair

## Motivation
Which geometric price follows from absolute rather than oscillation bounds?

## The idea
Use the sum of both heights for the oscillation, and keep the independent Lipschitz
price times the square root of the block width.

## Main results
* `holderQuotient_le_min_of_endpoint_heights` (all): the smaller of the two valid prices.

## Relations
Uses `abs_sub_div_sqrt_le_sqrt_mul`; applies to signed local Poisson errors.

## What stays open
A sharper oscillation needs more than the two endpoint heights.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Real

/-- A half-Hölder price on a block from two endpoint heights and a Lipschitz price.
The sum of the heights bounds the oscillation; the width also gives a separate price. -/
theorem holderQuotient_le_min_of_endpoint_heights {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {field : E → F} {left right : E} {upperLeft upperRight slope width : ℝ}
    (hl : ‖field left‖ ≤ upperLeft) (hr : ‖field right‖ ≤ upperRight) (hs : 0 ≤ slope)
    (hlip : ‖field left - field right‖ ≤ slope * ‖left - right‖)
    (hw : √‖left - right‖ ≤ width) :
    ‖field left - field right‖ / √‖left - right‖ ≤
      min (slope * width) (√((upperLeft + upperRight) * slope)) := by
  have oscillation := (norm_sub_le (field left) (field right)).trans (add_le_add hl hr)
  refine le_min ?_ (abs_sub_div_sqrt_le_sqrt_mul
    ((norm_nonneg _).trans oscillation) hs oscillation hlip)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw hs)
  rcases eq_or_lt_of_le (norm_nonneg (left - right)) with hz | hp
  · simp [← hz]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_assoc, Real.mul_self_sqrt hp.le]
    exact hlip

end PDE.Analysis
