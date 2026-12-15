module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Evaluating a power-law error bound at a finite radius

## Motivation
Which error estimate is uniform over an exterior region with a prescribed edge?

## The idea
Each nonpositive power decreases, even if the terms use different radii.

## Main results
* `le_at_radius_of_le_rpow_sum` (all): replace all exterior radii by a common lower bound.

## Relations
`Real.rpow_le_rpow_of_nonpos` is the scalar comparison.

## What stays open
An asymptotic limit does not supply the remainder coefficients.
-/

@[expose] public section

namespace PDE.Analysis

/-- A finite sum of radial remainders gives a uniform error at the specified positive radius. -/
theorem le_at_radius_of_le_rpow_sum {ι : Type*} (terms : Finset ι) {R F L : ℝ}
    {a r p : ι → ℝ} (hR : 0 < R) (ha : ∀ k ∈ terms, 0 ≤ a k)
    (hr : ∀ k ∈ terms, R ≤ r k) (hp : ∀ k ∈ terms, p k ≤ 0)
    (hF : F ≤ L + ∑ k ∈ terms, a k * r k ^ p k) : F ≤ L + ∑ k ∈ terms, a k * R ^ p k := by
  apply hF.trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR (hr k hk) (hp k hk)) (ha k hk)

end PDE.Analysis
