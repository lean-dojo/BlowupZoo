module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

/-!
# Signed coordinate bounds for radial dilation

## Motivation
How can a mesh bound radial dilation without a separate radial velocity table?

## The idea
Each coordinate dilation contributes in proportion to its squared coordinate. These weights
are nonnegative and sum to the squared radius. Zero coordinates contribute nothing.

## Main results
* `radial_dilation_mem_Icc` (all): coordinate enclosures bound the radial rate off the origin.
* `signed_cost_le_endpoint_max` (all): only one side of a signed loss can be active.

## Relations
Uses `EuclideanSpace.real_norm_sq_eq`; applied by `dampingCoefficient_axis_of_cell_endpoints`.

## What stays open
The two endpoints must enclose the velocity of the same field at the same observation.
-/

public section

namespace PDE.Analysis

/-- The radial dilation rate is between any common bounds for the coordinate dilation rates.
The enclosure need only hold on the nonzero coordinates. -/
theorem radial_dilation_mem_Icc {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    {velocity : ι → ℝ} {lower upper : ℝ} (hx : x ≠ 0)
    (bounds : ∀ j, x j ≠ 0 → velocity j / x j ∈ Set.Icc lower upper) :
    (∑ j, x j * velocity j) / ‖x‖ ^ 2 ∈ Set.Icc lower upper := by
  have hr := pow_pos (norm_pos_iff.mpr hx) 2
  have coord (j : ι) : lower * x j ^ 2 ≤ x j * velocity j ∧
      x j * velocity j ≤ upper * x j ^ 2 := by
    by_cases hz : x j = 0
    · simp [hz]
    obtain ⟨hl, hu⟩ := bounds j hz
    have cancel : velocity j / x j * x j ^ 2 = x j * velocity j := by field_simp
    exact ⟨(mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans_eq cancel,
      cancel.symm.trans_le (mul_le_mul_of_nonneg_right hu (sq_nonneg _))⟩
  constructor
  · apply (le_div_iff₀ hr).2
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (coord j).1
  · apply (div_le_iff₀ hr).2
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (coord j).2

/-- For two differently priced signs of one scalar, take the larger endpoint cost, not their
sum. This loses nothing when only the interval containing the scalar is known. -/
theorem signed_cost_le_endpoint_max {speed lower upper posCost negCost : ℝ}
    (h : speed ∈ Set.Icc lower upper) (hp : 0 ≤ posCost) (hn : 0 ≤ negCost) :
    posCost * max speed 0 + negCost * max (-speed) 0 ≤
      max (posCost * max upper 0) (negCost * max (-lower) 0) := by
  rcases le_total 0 speed with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (h.2.trans (le_max_left _ _)) hp).trans (le_max_left _ _)
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left ((neg_le_neg h.1).trans (le_max_left _ _)) hn).trans
      (le_max_right _ _)

end PDE.Analysis
