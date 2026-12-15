module

public import PDE.FDeriv.PartialDeriv.Energy
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz constants from coordinate derivative enclosures

## Motivation
Which Lipschitz constant is certified by local bounds on the individual derivative columns?

## The idea
The squared operator norm is at most the sum of the squared column norms. Bound that sum
on the given convex region, then apply the mean value theorem there.

## Main results
* `lipschitzOnWith_of_coordinate_caps` (all): a squared budget suffices in any finite dimension.

## Relations
Uses `PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq` and
`Convex.lipschitzOnWith_of_nnNorm_fderiv_le`.

## What stays open
The enclosures themselves are inputs.
-/

public section

namespace PDE.Analysis

/-- On a convex region, local column enclosures with squared sum at most `budget²` give
the Lipschitz constant `budget`, without summing column lengths. -/
theorem lipschitzOnWith_of_coordinate_caps {dim : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {field : ℝ^dim → F} {region : Set (ℝ^dim)} (conv : Convex ℝ region)
    (diff : ∀ point ∈ region, DifferentiableAt ℝ field point) (cap : Fin dim → ℝ)
    (cols : ∀ point ∈ region, ∀ index, ‖(∂[index] field) point‖ ≤ cap index) {budget : NNReal}
    (paid : ∑ index, cap index ^ 2 ≤ (budget : ℝ) ^ 2) : LipschitzOnWith budget field region := by
  apply conv.lipschitzOnWith_of_nnNorm_fderiv_le diff
  intro point member
  change ‖fderiv ℝ field point‖ ≤ (budget : ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) budget.coe_nonneg).mp
  refine (norm_fderiv_sq_le_sum_norm_partialDeriv_sq field point).trans (le_trans ?_ paid)
  exact Finset.sum_le_sum fun index _ ↦ pow_le_pow_left₀ (norm_nonneg _) (cols point member index) 2

end PDE.Analysis
