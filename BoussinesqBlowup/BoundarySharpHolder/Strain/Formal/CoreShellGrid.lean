module

public import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.RefinedShellGrid
import Mathlib.Tactic

/-!
# The competing core-and-annulus price

## Motivation
What does the other near-origin strain sum pay after its singular entry is overwritten?

## The idea
Pay the first square analytically outside the sum. Every remaining rectangle has positive
lower radius and can use an ordinary inverse-weight height. The whole-square analytic
price and the annular sum then both cover the same integral.

## Main results
* `strain_coreGrid_le_min` (all): an ordered grid, with only the core masked, pays the square.

## Relations
Uses `strain_refinedCell_le` and `setIntegral_coordinateRectangle_eq_sum`. Its price
competes with `strain_refinedParent_le` before the first tagged coefficient is reduced.

## What stays open
The endpoint enclosures, mask, and minimum must have the stated meaning in interval arithmetic.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory PDE.Analysis Finset

/-- Remove just the first cell from the numerical sum and pay exactly that square outside
it. The analytic bound and the resulting sum can compete by a minimum without discarding
part of the domain. No property of the ratio of adjacent positive knots is needed. -/
theorem strain_coreGrid_le_min {knots : ℕ → ℝ} (inc : StrictMono knots) (start : knots 0 = 0)
    {count : ℕ} (hn : 0 < count) {invWeight : ℝ^2 → ℝ}
    (hm : Measurable invWeight) (hw : ∀ pt, 0 ≤ invWeight pt)
    (lead : ∀ pt ∈ quadrant, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2)
    (height : ℕ → ℕ → ℝ) (hpos : ∀ i j, 0 ≤ height i j)
    (caps : ∀ i < count, ∀ j < count, ¬(i = 0 ∧ j = 0) →
      ∀ᵐ pt ∂volume.restrict (coordinateRectangle (knots i) (knots (i + 1)) (knots j)
        (knots (j + 1))), invWeight pt ≤ height i j) :
    let analytic := fun side : ℝ ↦ 16 / 25 * (√2 * side) ^ (5 / 2 : ℝ)
    let masked := fun i j ↦ if i = 0 ∧ j = 0 then 0 else
      4 * knots (i + 1) * knots (j + 1) / (knots i ^ 2 + knots j ^ 2) ^ 2 * height i j *
        (knots (i + 1) - knots i) * (knots (j + 1) - knots j)
    (∫ pt in coordinateRectangle 0 (knots count) 0 (knots count),
      4 * strainKernel pt * invWeight pt) ≤ min
      (analytic (knots 1) + ∑ j ∈ range count, ∑ i ∈ range count, masked i j)
      (analytic (knots count)) := by
  intro analytic masked
  have square (side : ℝ) (hs : 0 ≤ side) := integral_strain_le_analyticSquare hm hw lead hs
  have kn (i : ℕ) : 0 ≤ knots i := start ▸ inc.monotone (Nat.zero_le i)
  refine le_min ?_ (square _ (kn _))
  let center := fun (i j : ℕ) ↦ if i = 0 then if j = 0 then analytic (knots 1) else 0 else 0
  have one : (∑ j ∈ range count, ∑ i ∈ range count, center i j) = analytic (knots 1) := by
    simp [center, hn]
  rw [← one, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hint := integrableOn_strain_originRectangle hm hw lead (kn count) (kn count)
  rw [← start] at hint ⊢
  rw [setIntegral_coordinateRectangle_eq_sum knots knots inc.monotone inc.monotone _ _ hint,
    Finset.sum_comm]
  refine sum_le_sum fun j hj ↦ sum_le_sum fun i hi ↦ ?_
  by_cases hole : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hole
    simpa [center, masked, analytic, start] using square (knots 1) (kn 1)
  · have noCore : center i j = 0 := by
      by_cases hi₀ : i = 0 <;> simp_all [center]
    simp only [noCore, zero_add, masked, ite_eq_right hole]
    have sep : 0 < knots i ^ 2 + knots j ^ 2 := by
      rcases (show 0 < i ∨ 0 < j by omega) with hp | hp
      · have := inc hp; rw [start] at this; positivity
      · have := inc hp; rw [start] at this; positivity
    apply strain_refinedCell_le (kn _) (kn _) (inc.monotone i.le_succ) (inc.monotone j.le_succ)
      sep (hpos ..) (caps i (mem_range.mp hi) j (mem_range.mp hj) hole)
    exact hint.mono_set (coordinateRectangle_mono (inc.monotone (Nat.zero_le i))
      (inc.monotone (mem_range.mp hi)) (inc.monotone (Nat.zero_le j))
      (inc.monotone (mem_range.mp hj)))

end Boussinesq.BoundaryBlowup
