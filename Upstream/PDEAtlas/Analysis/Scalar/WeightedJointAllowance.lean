module

public import Upstream.PDEAtlas.Analysis.Scalar.JointAllowance
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A signed margin in damping and forcing units

## Motivation
What does a signed row in physical units imply about each allocated price?

## The idea
The two units differ by a positive constant. Normalize the damping, allocate in forcing units,
then convert back. An independent lower bound on the physical damping gives the upper bound
on the total forcing that the qualitative off-diagonal estimate needs.

## Main results
* `WeightedAllowance.covers` (all): the allocated entries cover the physical costs and pass.
* `WeightedAllowance.forcing_le` (all): a damping floor bounds the sum of the forcing entries.

## Relations
Uses `jointAllowance_covers` and `jointForcing_le_sub`. The specializations with constant
weights give the three one-point margins.

## What stays open
A signed physical margin must hold at the actual observation; allocation cannot provide it.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- The observed prices and the stored guesses for one row; damping is in physical units. -/
structure WeightedAllowance where
  /-- Physical damping. -/
  damp : ℝ
  /-- First physical forcing price. -/
  linear : ℝ
  /-- Second physical forcing price. -/
  nonlinear : ℝ
  /-- Stored damping guess, in damping units. -/
  rawDamp : ℝ
  /-- Stored first forcing guess. -/
  rawLinear : ℝ
  /-- Stored second forcing guess. -/
  rawNonlinear : ℝ

namespace WeightedAllowance

variable (row : WeightedAllowance) (energy scale rate : ℝ)

/-- Total forcing in its original units. -/
def forcing : ℝ := jointForcing (-rate * energy / scale) (row.damp * energy / scale)
  row.linear row.nonlinear (row.rawLinear + row.rawNonlinear)

/-- Allocated damping converted back from forcing units. -/
def allocatedDamp : ℝ := jointDamping (-rate * energy / scale) (row.damp * energy / scale)
  (row.rawDamp * energy / scale) (row.forcing energy scale rate) * scale / energy

/-- Allocated second forcing price; the first receives the balance of `forcing`. -/
def allocatedNonlinear : ℝ :=
  jointNonlinear row.linear row.nonlinear row.rawNonlinear (row.forcing energy scale rate)

/-- The physical stability row with no comparison to a stored entry in isolation. -/
def Paid : Prop := (row.linear + row.nonlinear) * scale + row.damp * energy ≤ -rate * energy

private theorem paid_normalized (hk : 0 < scale) (paid : row.Paid energy scale rate) :
    row.linear + row.nonlinear + row.damp * energy / scale ≤ -rate * energy / scale := by
  rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hk]
  exact le_sub_iff_add_le.mpr paid

/-- The three physical prices fit and the allocated row retains the prescribed damping rate. -/
theorem covers (he : 0 < energy) (hk : 0 < scale) (paid : row.Paid energy scale rate) :
    row.damp ≤ row.allocatedDamp energy scale rate ∧
      row.linear ≤ row.forcing energy scale rate - row.allocatedNonlinear energy scale rate ∧
      row.nonlinear ≤ row.allocatedNonlinear energy scale rate ∧
      rate * energy ≤ -row.allocatedDamp energy scale rate * energy -
        scale * row.forcing energy scale rate := by
  let allocated := jointDamping (-rate * energy / scale) (row.damp * energy / scale)
    (row.rawDamp * energy / scale) (row.forcing energy scale rate)
  obtain ⟨hd, hl, hn, total⟩ := jointAllowance_covers (row.rawDamp * energy / scale)
    (row.rawLinear + row.rawNonlinear) row.rawNonlinear
    (row.paid_normalized energy scale rate hk paid)
  change row.damp * energy / scale ≤ allocated at hd
  change allocated + row.forcing energy scale rate ≤ -rate * energy / scale at total
  refine ⟨(le_div_iff₀ he).mpr ((div_le_iff₀ hk).mp hd), hl, hn, ?_⟩
  change _ ≤ -(allocated * scale / energy) * energy - _
  rw [neg_mul, div_mul_cancel₀ _ he.ne']
  linarith only [(le_div_iff₀ hk).mp total]

/-- The qualitative upper bound in forcing units, independently of all stored guesses. -/
theorem forcing_le (he : 0 ≤ energy) (hk : 0 < scale) (paid : row.Paid energy scale rate)
    {height : ℝ} (floor : -height ≤ row.damp) :
    row.forcing energy scale rate ≤ (height - rate) * energy / scale := by
  have upper := jointForcing_le_sub (row.rawLinear + row.rawNonlinear)
    (row.paid_normalized energy scale rate hk paid)
  refine upper.trans ?_
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right floor he]) hk.le

/-- If the previously tested damping and joint forcing suffice, the new row holds and the
entire allocation is the former one, including the signed transfer between the forcing terms. -/
theorem retains (he : 0 < energy) (hk : 0 < scale) (hd : row.damp ≤ row.rawDamp)
    (hcost : row.linear + row.nonlinear ≤ row.rawLinear + row.rawNonlinear)
    (raw : (row.rawLinear + row.rawNonlinear) * scale + row.rawDamp * energy ≤ -rate * energy) :
    row.Paid energy scale rate ∧ row.forcing energy scale rate = row.rawLinear + row.rawNonlinear ∧
      row.allocatedDamp energy scale rate = row.rawDamp ∧
      row.allocatedNonlinear energy scale rate = row.rawNonlinear -
        budgetTransfer row.rawLinear row.rawNonlinear row.linear row.nonlinear := by
  have damp := mul_le_mul_of_nonneg_right hd he.le
  have margin : row.rawLinear + row.rawNonlinear + row.rawDamp * energy / scale ≤
      -rate * energy / scale := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hk]
    exact le_sub_iff_add_le.mpr raw
  have total : row.forcing energy scale rate = row.rawLinear + row.rawNonlinear :=
    jointForcing_fixed (div_le_div_of_nonneg_right damp hk.le) hcost margin
  refine ⟨(add_le_add (mul_le_mul_of_nonneg_right hcost hk.le) damp).trans raw, total, ?_, ?_⟩
  · have room := le_sub_iff_add_le.mpr ((add_comm (row.rawDamp * energy / scale)
        (row.rawLinear + row.rawNonlinear)).le.trans margin)
    unfold allocatedDamp jointDamping selectAllowance
    rw [total, min_eq_left room, max_eq_right (div_le_div_of_nonneg_right damp hk.le),
      div_mul_cancel₀ _ hk.ne', mul_div_cancel_right₀ _ he.ne']
  · unfold allocatedNonlinear
    rw [total]
    exact jointNonlinear_eq_sub_transfer hcost

end WeightedAllowance
end PDE.Analysis
