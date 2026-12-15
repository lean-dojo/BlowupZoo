module

public import Upstream.PDEAtlas.Analysis.Approximation.AngularCellBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PDE.Analysis.Approximation.PolynomialRemainder

/-!
# An angular quotient from adjacent prefix averages

## Motivation
What bounds a cell approaching the axis where the horizontal direction cosine vanishes?

## The idea
Use a zero trace and integrate the angular slope across the completed cells. An affine
comparison pays for the unfinished cell using only its two endpoint averages.

## Main results
* `abs_div_cos_le_of_prefix_cells` (all): the trace branch for a finite mesh.
* `abs_div_cos_le_height` (all): the value branch away from the vertical axis.

## Relations
Uses `abs_deriv_le_signed_secant` and `lipschitz_of_abs_deriv_le`.

## What stays open
The actual mesh and its enclosures are inputs. No division at an axis is used.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Approximation

open Set Finset Real

/-- If two adjacent primitive prices fit the same average, so does any stopped prefix between
them. The unnormalised comparisons also apply on the first cell, whose left knot is zero. -/
theorem abs_le_prefix_average_mul {knots slope : ℕ → ℝ} {field : ℝ → ℝ} {cell : ℕ}
    (steps : ∀ j ≤ cell, knots j < knots (j + 1)) (trace : field (knots 0) = 0)
    (inc : ∀ j ≤ cell, ∀ t ∈ Icc (knots j) (knots (j + 1)),
      |field t - field (knots j)| ≤ slope j * (t - knots j)) {point price : ℝ}
    (mem : point ∈ Icc (knots cell) (knots (cell + 1)))
    (left : ∑ j ∈ range cell, slope j * (knots (j + 1) - knots j) ≤ price * knots cell)
    (right : ∑ j ∈ range (cell + 1), slope j * (knots (j + 1) - knots j) ≤
      price * knots (cell + 1)) : |field point| ≤ price * point := by
  let completed := ∑ j ∈ range cell, slope j * (knots (j + 1) - knots j)
  have atKnot : |field (knots cell)| ≤ completed := by
    calc |field (knots cell)| = |∑ j ∈ range cell, (field (knots (j + 1)) - field (knots j))| := by
           rw [sum_range_sub (fun j ↦ field (knots j)), trace, sub_zero]
         _ ≤ ∑ j ∈ range cell, |field (knots (j + 1)) - field (knots j)| := abs_sum_le_sum_abs ..
         _ ≤ completed := sum_le_sum fun j hj ↦ inc j (mem_range.mp hj).le _
           ⟨(steps j (mem_range.mp hj).le).le, le_rfl⟩
  have interior := inc cell le_rfl point mem
  have triangle := abs_sub_le (field point) (field (knots cell)) 0
  simp only [sub_zero] at triangle
  rw [sum_range_succ] at right
  change completed + _ ≤ _ at right
  change completed ≤ _ at left
  by_cases hs : slope cell ≤ price
  · linarith only [triangle, interior, atKnot, left,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr mem.1)]
  · linarith only [triangle, interior, atKnot, right,
      mul_le_mul_of_nonneg_right (le_of_not_ge hs) (sub_nonneg.mpr mem.2)]

/-- The angular distance to the vertical axis times a lower sine on the cell is at most the
horizontal direction cosine. Neither endpoint requires division by zero. -/
theorem axis_distance_mul_sin_le_cos {lower angle : ℝ} (hl : 0 ≤ lower) (h : lower ≤ angle)
    (hu : angle < π / 2) : (π / 2 - angle) * sin lower ≤ cos angle := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope cos (fun x ↦ -sin x) hu
    continuous_cos.continuousOn (fun x _ ↦ hasDerivAt_cos x)
  rw [cos_pi_div_two, zero_sub] at hs
  have eq := (eq_div_iff (sub_pos.mpr hu).ne').mp hs
  have mono := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ lower)
    hc.2.le (h.trans hc.1.le)
  nlinarith only [eq, mul_le_mul_of_nonneg_left mono (sub_nonneg.mpr hu.le)]

/-- A height on an angular cell pays for division by the horizontal direction cosine when
the cell does not touch the vertical axis. -/
theorem abs_div_cos_le_height {value price angle upper : ℝ} (lo : 0 ≤ angle) (hi : angle ≤ upper)
    (edge : upper < π / 2) (height : |value| ≤ price) :
    |value| / cos angle ≤ price / cos upper := by
  have pos := cos_pos_of_mem_Ioo (show upper ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], edge⟩)
  have mono := cos_le_cos_of_nonneg_of_le_pi lo (by linarith [pi_pos] : upper ≤ π) hi
  exact div_le_div₀ ((abs_nonneg _).trans height) height pos mono

/-- A trace price for the angular distance pays for the same quotient on every cell bounded
away from the horizontal axis, including the cell reaching the vertical axis. -/
theorem abs_div_cos_le_axis_price {value price lower angle : ℝ} (lo : 0 < lower)
    (hi : lower ≤ angle) (edge : angle < π / 2) (trace : |value| ≤ price * (π / 2 - angle)) :
    |value| / cos angle ≤ price / sin lower := by
  have hs := sin_pos_of_pos_of_lt_pi lo (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show angle ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], edge⟩)
  have hp := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans trace) (sub_pos.mpr edge)
  apply (div_le_div_iff₀ hc hs).2
  calc |value| * sin lower ≤ (price * (π / 2 - angle)) * sin lower :=
         mul_le_mul_of_nonneg_right trace hs.le
       _ = price * ((π / 2 - angle) * sin lower) := mul_assoc ..
       _ ≤ _ := mul_le_mul_of_nonneg_left (axis_distance_mul_sin_le_cos lo.le hi edge) hp

/-- A signed knot secant and a curvature cap on each completed cell, together with the two
endpoint averages of the current cell, bound the physical quotient on its open vertical arc. -/
theorem abs_div_cos_le_of_prefix_cells {field first second : ℝ → ℝ} {knots cost curv : ℕ → ℝ}
    {cell : ℕ} (steps : ∀ j ≤ cell, knots j < knots (j + 1)) (zero : field (knots 0) = 0)
    (cont : ∀ j ≤ cell, ContinuousOn field (Icc (knots j) (knots (j + 1))))
    (jets : ∀ j ≤ cell, ∀ y ∈ Ioo (knots j) (knots (j + 1)),
      HasDerivAt field (first y) y ∧ HasDerivAt first (second y) y ∧ |second y| ≤ curv j)
    (slopes : ∀ j ≤ cell, |(field (knots (j + 1)) - field (knots j)) /
      (knots (j + 1) - knots j)| + curv j * (knots (j + 1) - knots j) ≤ cost j)
    {angle lower price : ℝ} (lo : 0 < lower) (hi : lower ≤ angle) (edge : angle < π / 2)
    (mem : π / 2 - angle ∈ Icc (knots cell) (knots (cell + 1)))
    (left : ∑ j ∈ range cell, cost j * (knots (j + 1) - knots j) ≤ price * knots cell)
    (right : ∑ j ∈ range (cell + 1), cost j * (knots (j + 1) - knots j) ≤
      price * knots (cell + 1)) : |field (π / 2 - angle)| / cos angle ≤ price / sin lower := by
  apply abs_div_cos_le_axis_price lo hi edge
  apply abs_le_prefix_average_mul steps zero _ mem left right
  intro j hj t ht
  have lip := lipschitz_of_abs_deriv_le (cont j hj) (fun y hy ↦ (jets j hj y hy).1)
    (fun y hy ↦ (abs_deriv_le_signed_secant (steps j hj) (cont j hj)
      (fun z hz ↦ (jets j hj z hz).1) (fun z hz ↦ (jets j hj z hz).2.1)
      (fun z hz ↦ (jets j hj z hz).2.2) hy).trans (slopes j hj))
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    lip t ht (knots j) ⟨le_rfl, (steps j hj).le⟩

end PDE.Analysis.Approximation
