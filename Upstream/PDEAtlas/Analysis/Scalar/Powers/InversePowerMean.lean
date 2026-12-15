module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The logarithmic slope of a sum of inverse powers

## Motivation
Where is the steepest radial logarithmic slope of a positive sum of inverse powers on a cell?

## The idea
Moving to a larger radius tilts the mass away from the larger exponents. Pair the terms
of the two weighted sums in opposite orders: their differences have a fixed sign.

## Main results
* `PDE.Analysis.inversePowerMean_le_at_lower` (all): the lower radius bounds the mean degree.

## Relations
Used by `Boussinesq.BoundaryBlowup.axisRadialSlope_le_corner_price` for the compact axis weight.

## What stays open
The result compares exact weights, not independently rounded upper endpoints.
-/

public section

open Finset

namespace PDE.Analysis

private theorem tilt_le {ι : Type*} [Fintype ι] (weight degree tilt : ι → ℝ)
    (hw : ∀ idx, 0 ≤ weight idx)
    (horder : ∀ left right, degree left ≤ degree right → tilt right ≤ tilt left) :
    (∑ idx, weight idx * tilt idx * degree idx) * (∑ idx, weight idx) ≤
      (∑ idx, weight idx * tilt idx) * (∑ idx, weight idx * degree idx) := by
  have pair (left right : ι) :
      weight left * tilt left * degree left * weight right +
        weight right * tilt right * degree right * weight left ≤
        weight left * tilt left * (weight right * degree right) +
          weight right * tilt right * (weight left * degree left) := by
    have pos : 0 ≤ (degree left - degree right) * (tilt right - tilt left) := by
      rcases le_total (degree left) (degree right) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (horder _ _ h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (horder _ _ h))
    nlinarith only [mul_nonneg (mul_nonneg (hw left) (hw right)) pos]
  have total := sum_le_sum (s := univ) fun left _ ↦ sum_le_sum (s := univ) fun right _ ↦
    pair left right
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at total
  linarith only [total]

/-- The negative logarithmic slope of a positive sum of inverse powers decreases with radius. -/
theorem inversePowerMean_le_at_lower {ι : Type*} [Fintype ι] (coeff degree : ι → ℝ)
    {lower radius : ℝ} (hl : 0 < lower) (hr : lower ≤ radius) (hc : ∀ idx, 0 ≤ coeff idx)
    (hp : ∃ idx, 0 < coeff idx) :
    (∑ idx, coeff idx * radius ^ (-degree idx) * degree idx) /
      (∑ idx, coeff idx * radius ^ (-degree idx)) ≤
        (∑ idx, coeff idx * lower ^ (-degree idx) * degree idx) /
          (∑ idx, coeff idx * lower ^ (-degree idx)) := by
  have total {rad : ℝ} (h : 0 < rad) : 0 < ∑ idx, coeff idx * rad ^ (-degree idx) := by
    obtain ⟨idx, hidx⟩ := hp
    exact sum_pos' (fun i _ ↦ mul_nonneg (hc i) (Real.rpow_nonneg h.le _))
      ⟨idx, mem_univ _, mul_pos hidx (Real.rpow_pos_of_pos h _)⟩
  apply (div_le_div_iff₀ (total (hl.trans_le hr)) (total hl)).mpr
  have bound := tilt_le (fun idx ↦ coeff idx * lower ^ (-degree idx)) degree
    (fun idx ↦ (radius / lower) ^ (-degree idx))
    (fun idx ↦ mul_nonneg (hc idx) (Real.rpow_nonneg hl.le _))
    (fun _ _ order ↦ Real.rpow_le_rpow_of_exponent_le ((one_le_div hl).mpr hr) (neg_le_neg order))
  have expand (idx : ι) : coeff idx * lower ^ (-degree idx) * (radius / lower) ^ (-degree idx) =
      coeff idx * radius ^ (-degree idx) := by
    rw [mul_assoc, ← Real.mul_rpow hl.le (div_nonneg (hl.trans_le hr).le hl.le),
      show lower * (radius / lower) = radius by field_simp]
  simp only [expand] at bound
  linarith only [bound]

end PDE.Analysis
