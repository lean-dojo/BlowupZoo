module

public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Repairing one branch of a clipped upper bound

## Motivation
How much does a minimum change when a growing upper bound moves to the other cell corner?

## The idea
Only the part of the increase below the competing cap is visible. Split according to whether
the competitor lies below, within or above the interval of the two candidate prices.

## Main results
* `min_add_sub_min_eq` (all): the exact visible part of a nonnegative increase.
* `min_affine_radial_price_sub` (all): the increase for a growing affine radial bound.
* `abs_product_le_clipped_radial_price` (all): charge the increase to the companion factor.
* `min_increase_eq_min_of_gaps` (all): the cost when both product alternatives change.

## Relations
This refines the one-sided comparison obtained from `abs_min_sub_min_le_max`.

## What stays open
An archived competitor may or may not hide the change.
-/

public section

namespace PDE.Analysis

/-- Raising one candidate of a minimum costs the lesser of the increase and the available room. -/
theorem min_add_sub_min_eq {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {cap price rise : α} (hr : 0 ≤ rise) :
    min cap (price + rise) - min cap price = min rise (max 0 (cap - price)) := by
  by_cases low : cap ≤ price
  · rw [min_eq_left (low.trans (le_add_of_nonneg_right hr)), min_eq_left low,
      max_eq_left (sub_nonpos.mpr low), min_eq_right hr, sub_self]
  · have high := le_of_not_ge low
    rw [min_eq_right high, max_eq_right (sub_nonneg.mpr high)]
    by_cases inside : cap ≤ price + rise
    · rw [min_eq_left inside, min_eq_right (sub_le_iff_le_add'.mpr inside)]
    · rw [min_eq_right (le_of_not_ge inside), min_eq_left (le_sub_iff_add_le'.mpr
        (le_of_not_ge inside)), add_sub_cancel_left]

/-- Exact excess when an affine growing price is converted using the upper, not lower, radius. -/
theorem min_affine_radial_price_sub {cap offset rate lower upper : ℝ} (hc : 0 ≤ rate)
    (hr : lower ≤ upper) :
    min cap (offset + rate * upper) - min cap (offset + rate * lower) =
      min (rate * (upper - lower)) (max 0 (cap - (offset + rate * lower))) := by
  have add : offset + rate * upper = (offset + rate * lower) + rate * (upper - lower) := by ring
  rw [add, min_add_sub_min_eq (mul_nonneg hc (sub_nonneg.mpr hr))]

/-- Apply the repaired cap to an actual signed product, without assuming the old cap is valid. -/
theorem abs_product_le_clipped_radial_price {velocity derivative cap offset rate lower upper
    radius companion : ℝ} (hc : 0 ≤ rate) (hcell : lower ≤ upper) (hr : radius ≤ upper)
    (hcap : |velocity| ≤ cap) (hvel : |velocity| ≤ offset + rate * radius)
    (hder : |derivative| ≤ companion) :
    |velocity * derivative| ≤ min cap (offset + rate * lower) * companion +
      min (rate * (upper - lower)) (max 0 (cap - (offset + rate * lower))) * companion := by
  have height : |velocity| ≤ min cap (offset + rate * upper) :=
    le_min hcap (hvel.trans (add_le_add_right (mul_le_mul_of_nonneg_left hr hc) _))
  rw [abs_mul, ← add_mul, ← min_affine_radial_price_sub hc hcell, add_sub_cancel]
  exact mul_le_mul height hder (abs_nonneg _) ((abs_nonneg _).trans height)

/-- The exact change of two alternative prices pays each increment after its old gap. -/
theorem min_increase_eq_min_of_gaps {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (left right first second : α) :
    min (left + first) (right + second) - min left right =
      min (left - min left right + first) (right - min left right + second) := by
  rw [← min_sub_sub_right]
  congr 1 <;> abel

end PDE.Analysis
