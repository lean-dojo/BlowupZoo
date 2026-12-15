module

public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Dividing a common allowance between two prices

## Motivation

How can a comparison of totals pay two signed prices without changing an already valid split?

## The idea

The admissible transfers form the interval from the first deficit to the second surplus.
Choose the point of this interval closest to zero. A transfer leaves the total unchanged.

## Main results

* `budgetTransfer_left` and `budgetTransfer_right` (all): the resulting entries cover both prices
  if the original total does. `budgetTransfer_eq_zero` fixes every already admissible split.
* `budgetTransfer_anti` (all): reducing the second price can only increase the transfer.

## Relations

Uses `le_max_left` and `max_le`. The one-point box estimates use the two new entries separately,
but their signed damping and off-diagonal bounds only use their unchanged total.

## What stays open

No comparison of totals follows from the choice of transfer alone.
-/

@[expose] public section

namespace PDE.Analysis

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Transfer from the second entry to the first. Under a joint bound this is the point nearest
zero between the first deficit and the second surplus. -/
def budgetTransfer (first second linear nonlinear : α) : α :=
  max (linear - first) (min 0 (second - nonlinear))

/-- The first entry covers its price after the transfer, even without a joint bound. -/
theorem budgetTransfer_left (first second linear nonlinear : α) :
    linear ≤ first + budgetTransfer first second linear nonlinear := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_max_left _ _

/-- When the total covers the two prices, the second entry covers its price after the transfer. -/
theorem budgetTransfer_right {first second linear nonlinear : α}
    (joint : linear + nonlinear ≤ first + second) :
    nonlinear ≤ second - budgetTransfer first second linear nonlinear := by
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine max_le ?_ (min_le_right _ _)
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, add_comm second]
  exact joint

/-- A valid split is fixed pointwise; no witness needs to change in that case. -/
theorem budgetTransfer_eq_zero {first second linear nonlinear : α}
    (left : linear ≤ first) (right : nonlinear ≤ second) :
    budgetTransfer first second linear nonlinear = 0 := by
  simp [budgetTransfer, min_eq_left (sub_nonneg.mpr right), max_eq_right (sub_nonpos.mpr left)]

/-- Lowering the second price cannot decrease the transfer to the first entry. -/
theorem budgetTransfer_anti {first second linear low high : α} (h : low ≤ high) :
    budgetTransfer first second linear high ≤ budgetTransfer first second linear low :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left h _))

end PDE.Analysis
