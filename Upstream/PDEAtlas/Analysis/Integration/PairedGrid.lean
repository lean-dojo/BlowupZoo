module

public import PDE.Analysis.Integration.Rectangle.Grid
import Mathlib.Tactic

/-!
# A rectangular sum with one jointly priced pair of cells

## Motivation
Can a finite neighbor pay for a singular corner without losing the rest of a grid sum?

## The idea
Split the parent into closed cells, which overlap only on null lines. Combine the first
two integrals in the bottom row, and sum the individual bounds everywhere else.

## Main results
* `setIntegral_le_grid_of_first_pair` (all): a joint price on the first pair suffices.

## Relations
Uses `setIntegral_coordinateRectangle_eq_sum` and `setIntegral_coordinateRectangle_split_left`.
The refined strain integral uses the bottom pair to avoid sampling the pole.

## What stays open
The geometric grid identity does not identify a computed price or a non-finite summand.
-/

public noncomputable section

namespace PDE.Analysis

open Finset MeasureTheory

/-- Sum the prices of a grid by columns and then by rows. Only the first two cells
in the bottom row may share a price; splitting their integral would require an
unnecessary isolated estimate at the pole. -/
theorem setIntegral_le_grid_of_first_pair {density : ℝ^2 → ℝ} {x y : ℕ → ℝ}
    (hx : Monotone x) (hy : Monotone y) (cols rows : ℕ) (price : ℕ → ℕ → ℝ)
    (hint : IntegrableOn density (coordinateRectangle (x 0) (x (2 + cols)) (y 0) (y (1 + rows))))
    (pair : ∫ pt in coordinateRectangle (x 0) (x 2) (y 0) (y 1), density pt ≤ price 0 0 + price 1 0)
    (rest : ∀ i < 2 + cols, ∀ j < 1 + rows, 2 ≤ i ∨ 1 ≤ j →
      (∫ pt in coordinateRectangle (x i) (x (i + 1)) (y j) (y (j + 1)), density pt) ≤ price i j) :
    (∫ pt in coordinateRectangle (x 0) (x (2 + cols)) (y 0) (y (1 + rows)), density pt) ≤
      ∑ j ∈ range (1 + rows), ∑ i ∈ range (2 + cols), price i j := by
  have small := hint.mono_set (coordinateRectangle_mono le_rfl (hx (show 2 ≤ 2 + cols by omega))
    le_rfl (hy (show 1 ≤ 1 + rows by omega)))
  rw [setIntegral_coordinateRectangle_split_left (hx (show 0 ≤ 1 by decide))
    (hx (show 1 ≤ 2 by decide)) small] at pair
  rw [setIntegral_coordinateRectangle_eq_sum x y hx hy _ _ hint, Finset.sum_comm]
  refine sum_le_sum fun j hj ↦ ?_
  have jr := mem_range.mp hj
  by_cases bottom : j = 0
  · subst j
    rw [Finset.sum_range_add, Finset.sum_range_add]
    apply add_le_add
    · simpa [Finset.sum_range_succ] using pair
    · refine sum_le_sum fun i hi ↦ rest _ ?_ _ jr (Or.inl (by omega))
      have := mem_range.mp hi; omega
  · exact sum_le_sum fun i hi ↦ rest i (mem_range.mp hi) j jr (Or.inr (by omega))

end PDE.Analysis
