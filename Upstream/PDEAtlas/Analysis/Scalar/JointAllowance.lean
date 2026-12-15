module

import Mathlib.Tactic.Abel
public import Upstream.PDEAtlas.Analysis.Scalar.BudgetTransfer

/-!
# Splitting a signed stability margin

## Motivation
Can a single physical margin pay a damping term and two forcing terms at the same observation?

## The idea
Choose the forcing total nearest its stored guess between its physical floor and the amount left
by the damping. In the same way choose the damping and the second forcing entry. The first
forcing entry receives the balance. All quantities use the units of the same signed comparison.

## Main results
* `jointAllowance_covers` (all): the three entries cover their prices and satisfy the margin.
* `jointAllowance_fixed` (all): no change is needed to an already admissible split.
* `jointNonlinear_mono` (all): lowering the second forcing price cannot raise its allocation.

## Relations
Uses `min_le_right` and `max_le`. The one-point stability margins require the three entries
separately; their off-diagonal estimate uses the forcing total alone.

## What stays open
No physical row inequality or numerical rounding reserve follows from the allocation.
-/

@[expose] public section

namespace PDE.Analysis

variable {α : Type*} [LinearOrder α]

/-- Select the stored guess between the physical floor and the available ceiling. -/
def selectAllowance (lo guess hi : α) : α := max lo (min guess hi)

private theorem select_upper {lo guess hi : α} (feasible : lo ≤ hi) :
    selectAllowance lo guess hi ≤ hi := max_le feasible (min_le_right _ _)

private theorem select_fixed {lo guess hi : α} (lower : lo ≤ guess) (upper : guess ≤ hi) :
    selectAllowance lo guess hi = guess := by
  simp only [selectAllowance, min_eq_left upper, max_eq_right lower]

variable [AddCommGroup α] [IsOrderedAddMonoid α]

/-- The total forcing allowance leaves room for the physical damping. -/
def jointForcing (limit damp linear nonlinear rawTotal : α) : α :=
  selectAllowance (linear + nonlinear) rawTotal (limit - damp)

/-- Damping allowance after the total forcing allocation. -/
def jointDamping (limit damp rawDamp forcing : α) : α :=
  selectAllowance damp rawDamp (limit - forcing)

/-- The second forcing allocation leaves room for the physical first entry. -/
def jointNonlinear (linear nonlinear rawNonlinear forcing : α) : α :=
  selectAllowance nonlinear rawNonlinear (forcing - linear)

/-- If the observed signed sum passes, all three physical entries fit at once. -/
theorem jointAllowance_covers {limit damp linear nonlinear : α} (rawDamp rawTotal rawNonlinear : α)
    (paid : linear + nonlinear + damp ≤ limit) :
    let forcing := jointForcing limit damp linear nonlinear rawTotal
    let allocated := jointNonlinear linear nonlinear rawNonlinear forcing
    damp ≤ jointDamping limit damp rawDamp forcing ∧ linear ≤ forcing - allocated ∧
      nonlinear ≤ allocated ∧ jointDamping limit damp rawDamp forcing + forcing ≤ limit := by
  dsimp only
  have total : jointForcing limit damp linear nonlinear rawTotal ≤ limit - damp :=
    select_upper (le_sub_iff_add_le.mpr paid)
  have floor : linear + nonlinear ≤ jointForcing limit damp linear nonlinear rawTotal :=
    le_max_left _ _
  refine ⟨le_max_left _ _, le_sub_iff_add_le.mpr ?_, le_max_left _ _, ?_⟩
  · rw [add_comm]
    have cap := le_sub_iff_add_le.mpr (by simpa only [add_comm nonlinear linear] using floor :
      nonlinear + linear ≤ jointForcing limit damp linear nonlinear rawTotal)
    exact le_sub_iff_add_le.mp (select_upper cap :
      jointNonlinear linear nonlinear rawNonlinear _ ≤ _)
  · have room : damp ≤ limit - jointForcing limit damp linear nonlinear rawTotal := by
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      exact le_sub_iff_add_le.mp total
    exact le_sub_iff_add_le.mp (select_upper room : jointDamping limit damp rawDamp _ ≤ _)

/-- The physical damping leaves a pointwise ceiling for the total forcing. A uniform physical
damping floor therefore suffices for the off-diagonal estimate. -/
theorem jointForcing_le_sub {limit damp linear nonlinear : α} (rawTotal : α)
    (paid : linear + nonlinear + damp ≤ limit) :
    jointForcing limit damp linear nonlinear rawTotal ≤ limit - damp :=
  select_upper (le_sub_iff_add_le.mpr paid)

/-- Already valid combined forcing and damping tests fix the total, also when neither raw
forcing entry separately bounds its price. -/
theorem jointForcing_fixed {limit damp linear nonlinear rawDamp rawTotal : α}
    (hd : damp ≤ rawDamp) (hcost : linear + nonlinear ≤ rawTotal)
    (margin : rawTotal + rawDamp ≤ limit) : jointForcing limit damp linear nonlinear rawTotal =
    rawTotal := select_fixed hcost (le_sub_iff_add_le.mpr ((add_le_add le_rfl hd).trans margin))

/-- Once the combined raw allowance is admissible, the assigned second entry is exactly the
previous two-price transfer, not necessarily its raw guess. -/
theorem jointNonlinear_eq_sub_transfer {linear nonlinear rawLinear rawNonlinear : α}
    (paid : linear + nonlinear ≤ rawLinear + rawNonlinear) :
    jointNonlinear linear nonlinear rawNonlinear (rawLinear + rawNonlinear) =
      rawNonlinear - budgetTransfer rawLinear rawNonlinear linear nonlinear := by
  unfold jointNonlinear selectAllowance budgetTransfer
  rw [← min_sub_sub_left, ← max_sub_sub_left, sub_zero, sub_sub_cancel]
  have rev : rawNonlinear - (linear - rawLinear) = rawLinear + rawNonlinear - linear := by abel
  rw [rev, max_min_distrib_left, max_comm nonlinear rawNonlinear, min_comm]
  have allowed : nonlinear ≤ rawLinear + rawNonlinear - linear := le_sub_iff_add_le.mpr
    (by simpa only [add_comm nonlinear linear] using paid)
  rw [max_eq_right allowed]

/-- An admissible stored split yields the same damping, forcing sum and nonlinear entry. -/
theorem jointAllowance_fixed {limit damp linear nonlinear rawDamp rawLinear rawNonlinear : α}
    (hd : damp ≤ rawDamp) (hl : linear ≤ rawLinear) (hn : nonlinear ≤ rawNonlinear)
    (margin : rawLinear + rawNonlinear + rawDamp ≤ limit) :
    let forcing := jointForcing limit damp linear nonlinear (rawLinear + rawNonlinear)
    forcing = rawLinear + rawNonlinear ∧ jointDamping limit damp rawDamp forcing = rawDamp ∧
      jointNonlinear linear nonlinear rawNonlinear forcing = rawNonlinear := by
  dsimp only
  have summed : jointForcing limit damp linear nonlinear (rawLinear + rawNonlinear) =
      rawLinear + rawNonlinear := select_fixed (add_le_add hl hn)
        (le_sub_iff_add_le.mpr ((add_le_add le_rfl hd).trans margin))
  rw [summed]
  have cap := le_sub_iff_add_le.mpr (by simpa only [add_comm rawDamp] using margin :
    rawDamp + (rawLinear + rawNonlinear) ≤ limit)
  refine ⟨rfl, select_fixed hd cap,
    select_fixed hn (le_sub_iff_add_le.mpr ?_)⟩
  rw [add_comm]
  exact add_le_add hl le_rfl

/-- Reducing a physical nonlinear cost can only reduce its final allocation. No sign of the
damping or either forcing entry is needed. -/
theorem jointNonlinear_mono {low high : α} (bound : low ≤ high)
    (limit damp linear rawTotal raw : α) :
    jointNonlinear linear low raw (jointForcing limit damp linear low rawTotal) ≤
      jointNonlinear linear high raw (jointForcing limit damp linear high rawTotal) := by
  have forcing : jointForcing limit damp linear low rawTotal ≤
      jointForcing limit damp linear high rawTotal := max_le_max (add_le_add le_rfl bound) le_rfl
  exact max_le_max bound (min_le_min le_rfl (sub_le_sub_right forcing _))

end PDE.Analysis
