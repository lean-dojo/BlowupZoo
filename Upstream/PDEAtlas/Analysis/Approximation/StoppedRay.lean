module

public import Upstream.PDEAtlas.Analysis.Approximation.AxisPrefixPrice
import PDE.Analysis.Approximation.PolynomialRemainder

/-!
# An axis quotient from a stopped row of derivative prices

## Motivation
How does a prefix average control a physical quotient without paying the largest derivative?

## The idea
Start at the zero trace. Sum the derivative prices times the completed cell widths.
On the last cell the accumulated upper bound is affine. It suffices to compare it
to the requested linear price at both ends, without dividing by a zero knot.

## Main results
* `RayAverageBound.abs_div_le` (all): bound the quotient of a differentiable trace.
* `RayAverageBound.of_uniform` and `RayAverageBound.scale` (all): the former constant
  slope test suffices, and nonnegative scaling respects the average.

## Relations
Uses `abs_le_prefix_average_mul` and `lipschitz_of_abs_deriv_le`.

## What stays open
The bounds on each open cell must hold for the same physical derivative.
-/

@[expose] public section

namespace PDE.Analysis.Approximation

open Set Finset

/-- A finite row along a ray, including its last (possibly only partially traversed) cell.
The two unnormalised endpoint prices include the first cell starting at zero. -/
def RayAverageBound (cost : ℝ → ℝ) (point price : ℝ) : Prop :=
  ∃ (cell : ℕ) (knot slope : ℕ → ℝ), knot 0 = 0 ∧
    (∀ j ≤ cell, 0 ≤ knot j ∧ knot j < knot (j + 1)) ∧
    point ∈ Icc (knot cell) (knot (cell + 1)) ∧
    (∀ j ≤ cell, ∀ t ∈ Ioo (knot j) (knot (j + 1)), cost t ≤ slope j) ∧
    (∑ j ∈ range cell, slope j * (knot (j + 1) - knot j)) ≤ price * knot cell ∧
    (∑ j ∈ range (cell + 1), slope j * (knot (j + 1) - knot j)) ≤ price * knot (cell + 1)

/-- An old uniform derivative test is a single cell ending at the observation. -/
theorem RayAverageBound.of_uniform {cost : ℝ → ℝ} {point price : ℝ} (hp : 0 < point)
    (bound : ∀ t ∈ Ioo 0 point, cost t ≤ price) : RayAverageBound cost point price := by
  refine ⟨0, fun j ↦ if j = 0 then 0 else point, fun _ ↦ price, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simpa using hp
  · simpa using hp.le
  · simpa using bound
  · simp
  · simp

/-- A uniform price on the segment parametrized by its fraction of the observation length
gives the same one-cell witness in physical coordinates. -/
theorem RayAverageBound.of_unit {cost : ℝ → ℝ} {point price : ℝ} (hp : 0 < point)
    (bound : ∀ s ∈ Ioo (0 : ℝ) 1, cost (s * point) ≤ price) :
    RayAverageBound cost point price := by
  apply RayAverageBound.of_uniform hp
  intro t ht
  simpa only [div_mul_cancel₀ _ hp.ne'] using
    bound (t / point) ⟨div_pos ht.1 hp, (div_lt_one hp).2 ht.2⟩

/-- A relaxed problem may use smaller derivative prices than a common nonnegative multiple
of the old ones. The same knots then certify the scaled allowance. -/
theorem RayAverageBound.scale {cost next : ℝ → ℝ} {point price factor : ℝ}
    (test : RayAverageBound cost point price) (hf : 0 ≤ factor)
    (le : ∀ t, 0 < t → next t ≤ factor * cost t) :
    RayAverageBound next point (factor * price) := by
  obtain ⟨cell, knot, slope, start, steps, mem, heights, left, right⟩ := test
  refine ⟨cell, knot, fun j ↦ factor * slope j, start, steps, mem, ?_, ?_, ?_⟩
  · intro j hj t ht
    exact (le t ((steps j hj).1.trans_lt ht.1)).trans
      (mul_le_mul_of_nonneg_left (heights j hj t ht) hf)
  · simpa only [mul_assoc, ← mul_sum] using mul_le_mul_of_nonneg_left left hf
  · simpa only [mul_assoc, ← mul_sum] using mul_le_mul_of_nonneg_left right hf

/-- Adding a constant to every gradient adds exactly that constant to its average, because
the mesh widths telescope to the last coordinate. The original knots can be retained. -/
theorem RayAverageBound.const_add {cost : ℝ → ℝ} {point price : ℝ}
    (test : RayAverageBound cost point price) (extra : ℝ) :
    RayAverageBound (fun t ↦ extra + cost t) point (extra + price) := by
  obtain ⟨cell, knot, slope, start, steps, mem, heights, left, right⟩ := test
  have translate (n : ℕ) :
      ∑ j ∈ range n, (extra + slope j) * (knot (j + 1) - knot j) =
        extra * knot n + ∑ j ∈ range n, slope j * (knot (j + 1) - knot j) := by
    induction n with
    | zero => simp [start]
    | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring
  refine ⟨cell, knot, fun j ↦ extra + slope j, start, steps, mem, ?_, ?_, ?_⟩
  · exact fun j hj t ht ↦ add_le_add le_rfl (heights j hj t ht)
  · rw [translate, add_mul]
    exact add_le_add le_rfl left
  · rw [translate, add_mul]
    exact add_le_add le_rfl right

/-- A continuous zero trace whose derivative fits the row has the claimed quotient at any
positive observation. Only open cell interiors need enclose derivatives. -/
theorem RayAverageBound.abs_div_le {cost field derivative : ℝ → ℝ} {point price : ℝ}
    (test : RayAverageBound cost point price) (hp : 0 < point) (zero : field 0 = 0)
    (cont : ContinuousOn field (Ici 0)) (diff : ∀ t, 0 < t → HasDerivAt field (derivative t) t)
    (bound : ∀ t, 0 < t → |derivative t| ≤ cost t) : |field point / point| ≤ price := by
  obtain ⟨cell, knot, slope, start, steps, mem, heights, left, right⟩ := test
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine abs_le_prefix_average_mul (fun j hj ↦ (steps j hj).2) (start ▸ zero) ?_ mem left right
  intro j hj t ht
  obtain ⟨nonneg, lt⟩ := steps j hj
  have lip := lipschitz_of_abs_deriv_le (cont.mono (fun _ h ↦ nonneg.trans h.1))
    (fun s hs ↦ diff s (nonneg.trans_lt hs.1))
    (fun s hs ↦ (bound s (nonneg.trans_lt hs.1)).trans (heights j hj s hs))
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    lip t ht (knot j) ⟨le_rfl, lt.le⟩

/-- Nonnegative slope prices give a nonnegative ratio allowance, without requiring an
admissible history to exist. Apply the comparison to the identically zero trace. -/
theorem RayAverageBound.nonneg {cost : ℝ → ℝ} {point price : ℝ}
    (test : RayAverageBound cost point price) (hp : 0 < point)
    (positive : ∀ t, 0 < t → 0 ≤ cost t) : 0 ≤ price := by
  simpa using test.abs_div_le (field := fun _ ↦ 0) (derivative := fun _ ↦ 0) hp rfl
    continuousOn_const (fun t _ ↦ hasDerivAt_const t 0) (fun t ht ↦ by simpa using positive t ht)

end PDE.Analysis.Approximation
