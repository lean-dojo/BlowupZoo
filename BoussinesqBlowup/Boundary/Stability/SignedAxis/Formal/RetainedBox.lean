module

public import BoussinesqBlowup.Boundary.Interfaces.BoxCertificates
public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.OnePointAllocation

/-!
# What the physical test changes for already valid tables

## Motivation
Does introducing an allocation for damping change an already admissible stability budget?

## The idea
If the former damping, total forcing and signed margin were valid, the former total lies in
the admissible interval. Clamping fixes it. Damping and both forcing entries are then exactly
those of the earlier two-forcing allocation. If the pair cap also bounded every allocated
total on the box, that cap is itself the greatest element of the set defining the new cap.

## Main results
* `StabilityTables.glue_retains_onePoint` (all): recover all three former entries on the box.
* `StabilityTables.boxCap_eq_of_forcing_le` (all): recover the old uniform cap, even on an
  empty box.

## Relations
Uses `WeightedAllowance.retains` and the definitions of `StabilityTables.glue` and
`StabilityTables.boxCap`.

## What stays open
This compatibility statement does not certify physical damping at a rounded source parameter.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Analysis

variable (b : StabilityTables) (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)

/-- No increase of the old off-diagonal cap is necessary when it bounds the joint prices.
The cap is inserted in the defining supremum, so no nonempty-box hypothesis is needed. -/
theorem StabilityTables.boxCap_eq_of_forcing_le {rate Y : ℝ}
    (bounded : ∀ w : SupWeight, ∀ x ∈ boxRegion Y,
      (w.observation P br bf b x).forcing energyThreshold w.forcingScale rate ≤
        b.offDiagonalBound) :
    b.boxCap P br bf rate Y = b.offDiagonalBound := by
  unfold StabilityTables.boxCap
  apply IsGreatest.csSup_eq
  refine ⟨mem_insert _ _, ?_⟩
  intro price hp
  rcases mem_insert_iff.mp hp with rfl | ⟨w, x, hx, rfl⟩
  · exact le_rfl
  · exact bounded w x hx

/-- On a point where the old damping and combined forcing already pay their signed margin,
gluing returns the same damping and the same signed transfer between the two forcing entries.
In particular this does not require either raw forcing guess to dominate its separate cost. -/
theorem StabilityTables.glue_retains_onePoint (A : VelocityApproximation) (v : VelocityBudget A)
    (rate Y Y₂ : ℝ) (sep : SeparatedPairBudget) (far : FarPairBudget) (w : SupWeight) {x : ℝ^2}
    (hx : x ∈ boxRegion Y) (old : let row := w.observation P br bf b x
      row.damp ≤ row.rawDamp ∧ row.linear + row.nonlinear ≤ row.rawLinear + row.rawNonlinear ∧
        (row.rawLinear + row.rawNonlinear) * w.forcingScale + row.rawDamp * energyThreshold ≤
          -rate * energyThreshold) :
    let row := w.observation P br bf b x
    let shift := budgetTransfer row.rawLinear row.rawNonlinear row.linear row.nonlinear
    let result := w.observation P br bf (b.glue P br bf A v rate Y Y₂ sep far) x
    result.rawDamp = row.rawDamp ∧ result.rawLinear = row.rawLinear + shift ∧
      result.rawNonlinear = row.rawNonlinear - shift := by
  let row := w.observation P br bf b x
  let shift := budgetTransfer row.rawLinear row.rawNonlinear row.linear row.nonlinear
  obtain ⟨_, total, damp, nonlinear⟩ := row.retains energyThreshold w.forcingScale rate
    energyThreshold_pos w.forcingScale_pos old.1 old.2.1 old.2.2
  have linear : row.forcing energyThreshold w.forcingScale rate -
      row.allocatedNonlinear energyThreshold w.forcingScale rate = row.rawLinear + shift := by
    rw [total, nonlinear]
    dsimp only [shift]
    abel
  cases w <;>
    simpa [StabilityTables.glue, StabilityTables.glue.damping, StabilityTables.glue.total,
      StabilityTables.glue.nonlinear, row, shift, SupWeight.observation, hx] using
      And.intro damp (And.intro linear nonlinear)

/-- If the separate pair entries were valid at the chosen base, the new physical test holds,
the allocated entries are exactly the old entries, and the off-diagonal sum is unchanged. -/
theorem StabilityTables.pairEntries_eq_of_raw (A : VelocityApproximation) (v : VelocityBudget A)
    (rate : ℝ) (i : Fin 3) {x z : ℝ^2} (ho : x 0 ≤ z 0) (hne : x ≠ z) :
    let row := b.pairObservation P A v i x z
    row.damp ≤ row.rawDamp → row.linear ≤ row.rawLinear →
    row.rawLinear + row.rawNonlinear + row.rawDamp * energyThreshold ≤ -rate * energyThreshold →
    row.Paid energyThreshold 1 rate ∧
      b.pairEntries P A v rate i x z = (row.rawDamp, row.rawLinear) ∧
      row.forcing energyThreshold 1 rate = row.rawLinear + row.rawNonlinear := by
  intro row hd hl hm
  have combined : row.linear + row.nonlinear ≤ row.rawLinear + row.rawNonlinear :=
    add_le_add hl le_rfl
  obtain ⟨paid, total, damping, _⟩ := row.retains energyThreshold 1 rate energyThreshold_pos
    zero_lt_one hd combined (by simpa only [mul_one] using hm)
  refine ⟨paid, ?_, total⟩
  simp only [StabilityTables.pairEntries, ite_eq_left (And.intro ho hne)]
  change (row.allocatedDamp energyThreshold 1 rate, row.forcing energyThreshold 1 rate -
    row.rawNonlinear) = _
  rw [damping, total, add_sub_cancel_right]

/-- The inserted old cap remains the supremum if it dominated the pair costs already. -/
theorem StabilityTables.sSup_compactPairCosts_eq (A : VelocityApproximation) (v : VelocityBudget A)
    (rate Y radius : ℝ) (bounded : ∀ i x z, IsBoxPair Y radius x z → x 0 ≤ z 0 → x ≠ z →
      (b.pairObservation P A v i x z).forcing energyThreshold 1 rate ≤ b.offDiagonalBound) :
    sSup (b.compactPairCosts P A v rate Y radius) = b.offDiagonalBound := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_insert _ _, ?_⟩
  rintro price (rfl | ⟨i, x, z, inside, order, distinct, rfl⟩)
  · exact le_rfl
  · exact bounded i x z inside order distinct

end Boussinesq.BoundaryBlowup
