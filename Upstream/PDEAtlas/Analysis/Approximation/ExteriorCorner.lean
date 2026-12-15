module

public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.Tactic.Tauto

/-!
# Crossing the boundary of a product region

## Motivation
Which intermediate corner permits exterior estimates on both steps of a rectangular path?

## The idea
An exterior coordinate at an endpoint survives at one of the mixed corners. Price both legs
through that corner and compare the cheaper complete path with their sum.

## Main results
* `min_path_cost_le_of_exterior` (all): the horizontal and vertical budgets suffice together.

## Relations
Used by `Budgets.residualPair_of_exterior_legs`.

## What stays open
The costs of the two directional steps require separate estimates.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- One of the two rectangle corners inherits an exterior coordinate from either endpoint.
Both directional estimates then apply to the legs meeting at that corner. -/
theorem min_path_cost_le_of_exterior {X Y K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {outX : X → Prop} {outY : Y → Prop} {a b : X} {c d : Y}
    {horizontal vertical : K} (cost : X → Y → X → Y → K)
    (hh : ∀ y, y = c ∨ y = d → (outX a ∨ outX b ∨ outY y) → cost a y b y ≤ horizontal)
    (hv : ∀ x, x = a ∨ x = b → (outY c ∨ outY d ∨ outX x) → cost x c x d ≤ vertical)
    (ho : (outX a ∨ outY c) ∨ outX b ∨ outY d) :
    min (cost a c b c + cost b c b d) (cost a c a d + cost a d b d) ≤ horizontal + vertical := by
  rcases (show (outX b ∨ outY c) ∨ (outX a ∨ outY d) by tauto) with hp | hq
  · exact (min_le_left ..).trans (add_le_add (hh c (.inl rfl) (by tauto))
      (hv b (.inr rfl) (by tauto)))
  · rw [add_comm horizontal vertical]
    exact (min_le_right ..).trans (add_le_add (hv a (.inl rfl) (by tauto))
      (hh d (.inr rfl) (by tauto)))

end PDE.Analysis
