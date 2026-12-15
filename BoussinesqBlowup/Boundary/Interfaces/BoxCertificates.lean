/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.OnePointObservation

/-!
# The stability conditions on the box of the mesh

## Motivation

Which inequalities are assumed on the bounded part of the quadrant, where the papers check the
stability conditions cell by cell, and how are the tables of the whole quadrant made from the
tables on the box? (question `bb-assumed`)

## The idea

`BoxCertificates` states what the cell checks of Chen and Hou, Part I, Appendix D.1 and
Supplementary material I, Section 8 (cases (a.1)-(a.3)) must establish on a bounded region: the
three one-point comparisons price the damping and both forcing terms at one observation. Allocate
the common signed allowance among these three prices, retaining any admissible stored split. Pair
entries share a margin at the base; the exterior has its own tests. The links and final
inequalities for the whole quadrant then follow from the box and far-field hypotheses.

In the papers the box is the box of the mesh, `Y = y_{N-1}` with `N = 748` knots and
`y_{N-1} > 10^{15}`, the inner box of the separated pairs is `[0, Y₂]²` with `Y₂ = y_{N₂-1}`,
`N₂ = 730`, and `ρ = R₁ = 5000`, Supplementary material I (8.4). In Lean `Y` and `Y₂` are the
fields `boxEdge` and `innerEdge` of `Budgets`. The pairs of the box at distance below `R₁` are
the cell pairs of cases (a.1)-(a.2) (one cell in `[0, y_{N₁}]²`, `N₁ = 706`, and index differences
at most `n_{R₁}`, or neighbouring cells), and of case (a.3) (cells at least two apart outside
`[0, y_{N₁-2}]²`), for which the reduction of the separated pairs with the cell gap as separation
applies.

## Main results

* `IsBoxPair`: the pairs of the box `[0, Y]²` at distance less than `ρ` (definition).
* `BoxCertificates`: the hypotheses on the box (definition). Its fields are the upper bounds of
  three signed one-point margins and one joint close-pair margin.
* `max3`, `farOffDiagonal`: the largest of three numbers, and the bound of the off-diagonal sums
  beyond the box (definitions).
* `StabilityTables.glue`: the glued tables (definition).

## Relations

The tables `StabilityTables` and the budgets are defined in `Interfaces/Certificates.lean`. The
bound formulas are those of `Interfaces/DecayingWeightLinks.lean`,
`Interfaces/GrowingWeightLinks.lean` and `Interfaces/HolderBounds.lean`; `boxRegion` and the
far-field budgets are from `Interfaces/FarFieldCertificates.lean` and
`Interfaces/HolderFarFieldCertificates.lean`.

`Interfaces/Bundle.lean` has `BoxCertificates` as the field `NumericalBounds.box`, and the field
`FiniteRankData.Spec.stability_eq` says that the tables of the whole quadrant are the glued
tables. `Stability/FarFieldGlue.lean` proves the conditions on the whole quadrant from the box
and the far field (`Certificates.inequality`, `Certificates.decayingWeight`,
`Certificates.growingWeight`, `Certificates.holderLinear`).

## What stays open

`BoxCertificates` is a hypothesis: no field is proved here for a profile and for tables. The
paper prints no table.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1 and Supplementary
  material I, (8.4) and Section 8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The pairs of the box `[0, Y]²` at distance less than `ρ`. -/
def IsBoxPair (Y ρ : ℝ) (x z : ℝ^2) : Prop :=
  x ∈ boxRegion Y ∧ z ∈ boxRegion Y ∧ ‖x - z‖ < ρ

open Classical in
/-- Keep the observed nonlinear charge on the compact ordered pairs and preserve the
raw table elsewhere. In particular the base selection and both other prices are untouched. -/
def StabilityTables.withCompactCharge (b : StabilityTables) (Y radius : ℝ)
    (charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) : StabilityTables :=
  { b with nonlinearHolder := chargeOnOrderedPairs (IsBoxPair Y radius) b.nonlinearHolder charge }

/-- On a tested pair, the joint margin includes the assembled nonlinear forcing. -/
theorem StabilityTables.le_withCompactCharge (b : StabilityTables) {Y radius : ℝ}
    (charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (j : Fin 3) {x z : ℝ^2}
    (pair : IsBoxPair Y radius x z) (ordered : x 0 ≤ z 0) (distinct : x ≠ z) :
    charge j x z ≤ (b.withCompactCharge Y radius charge).nonlinearHolder j x z := by
  exact le_chargeOnOrderedPairs b.nonlinearHolder charge j pair ordered distinct

/-- The whole box, hence the glued table and every raw cap, is unchanged if the old
compact nonlinear link holds. No comparison on an untested pair is required. -/
theorem StabilityTables.withCompactCharge_eq (b : StabilityTables) {Y radius : ℝ}
    (charge : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (paid : ∀ j x z, IsBoxPair Y radius x z →
      x 0 ≤ z 0 → x ≠ z → charge j x z ≤ b.nonlinearHolder j x z) :
    b.withCompactCharge Y radius charge = b := by
  unfold withCompactCharge
  rw [chargeOnOrderedPairs_eq _ _ paid]

/-- The physical damping and linear price at one base, with the same retained nonlinear
entry on both sides of the allocation. -/
def StabilityTables.pairObservation (b : StabilityTables) (P : FrozenProfile)
    (A : VelocityApproximation) (v : VelocityBudget A) (i : Fin 3) (x z : ℝ^2) :
    PDE.Analysis.WeightedAllowance :=
  ⟨P.holderDampingCoefficient i (if b.basePoint i x z then x else z) x z,
    P.linearHolderBound A v i (b.basePoint i x z) x z energyThreshold, b.nonlinearHolder i x z,
    b.dampHolder i x z, b.linearHolder i x z, b.nonlinearHolder i x z⟩

open Classical in
/-- Keep untested entries. On ordered distinct pairs the linear price receives the total
minus the retained nonlinear allocation; the damping receives the remaining margin. -/
def StabilityTables.pairEntries (b : StabilityTables) (P : FrozenProfile)
    (A : VelocityApproximation) (v : VelocityBudget A) (rate : ℝ) (i : Fin 3) (x z : ℝ^2) :
    ℝ × ℝ :=
  let row := b.pairObservation P A v i x z
  if x 0 ≤ z 0 ∧ x ≠ z then
    (row.allocatedDamp energyThreshold 1 rate, row.forcing energyThreshold 1 rate - row.nonlinear)
  else (row.rawDamp, row.rawLinear)

/-- The old cap is included, even when the box contains no tested pair. -/
def StabilityTables.compactPairCosts (b : StabilityTables) (P : FrozenProfile)
    (A : VelocityApproximation) (v : VelocityBudget A) (rate Y radius : ℝ) : Set ℝ :=
  insert b.offDiagonalBound {cost | ∃ i x z, IsBoxPair Y radius x z ∧ x 0 ≤ z 0 ∧ x ≠ z ∧
    cost = (b.pairObservation P A v i x z).forcing energyThreshold 1 rate}

/-- **The certificates on the box**: the fields of `InequalityCertificates` and of the link
structures `DecayingWeightLinks`, `GrowingWeightLinks`, `HolderLinearCertificates` (its
`linear_le`) for the tables `b` at the points of `boxRegion Y` and the ordered pairs of
`IsBoxPair Y ρ`. -/
structure BoxCertificates (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (A : VelocityApproximation) (v : VelocityBudget A) (rate : ℝ) (b : StabilityTables)
    (Y ρ : ℝ) : Prop where
  /-- The decay signed physical margin at the observation, not three separate maxima. -/
  decay : ∀ i, ∀ x ∈ boxRegion Y,
    (SupWeight.decay i).margin P br bf rate x
  /-- The axis signed physical margin at the observation, not three separate maxima. -/
  axis : ∀ x ∈ boxRegion Y,
    SupWeight.axis.margin P br bf rate x
  /-- The grow signed physical margin at the observation, not three separate maxima. -/
  grow : ∀ i, ∀ x ∈ boxRegion Y,
    (SupWeight.grow i).margin P br bf rate x
  /-- At the selected base the nominal damping pays for the linear envelope and the retained
  nonlinear price together. The latter includes the perturbation of the gap derivative. -/
  holder : ∀ i x z, IsBoxPair Y ρ x z → x 0 ≤ z 0 → x ≠ z →
    (b.pairObservation P A v i x z).Paid energyThreshold 1 rate

/-- The three named hypotheses apply to the physical row of every one-point weight. -/
theorem BoxCertificates.onePointPaid {P br bf A v rate b Y ρ}
    (test : BoxCertificates P br bf A v rate b Y ρ) (weight : SupWeight) {x : ℝ^2}
    (hx : x ∈ boxRegion Y) : weight.margin P br bf rate x := by
  cases weight with
  | decay i => exact test.decay i x hx
  | grow i => exact test.grow i x hx
  | axis => exact test.axis x hx

/-- Least upper bound of the retained pair cap and the allocated totals on the actual box.
Inserting the old cap handles the empty box without a default value. -/
def StabilityTables.boxCap (b : StabilityTables) (P : FrozenProfile) (br : ResidualBudget)
    (bf : ForcingBudget) (rate Y : ℝ) : ℝ :=
  sSup (insert b.offDiagonalBound {price | ∃ (w : SupWeight) (x : ℝ^2), x ∈ boxRegion Y ∧
    price = (w.observation P br bf b x).forcing energyThreshold w.forcingScale rate})

/-! ### The glued tables -/

/-- The largest of three numbers. -/
def max3 (f : Fin 3 → ℝ) : ℝ :=
  max (f 0) (max (f 1) (f 2))

/-- Each of the three numbers is at most `max3`. -/
theorem le_max3 (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ max3 f := by
  unfold max3
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The bound of the off-diagonal sums beyond the box: the far-field values of the one-point
bounds, the bound on separated pairs and the bound on far pairs. -/
def farOffDiagonal (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
    (rate Y₂ : ℝ) (bP : FarPairBudget) : ℝ :=
  max (max3 fun i ↦ P.exteriorAllowance i (decayDegree i) rate 1)
    (max (max3 fun i ↦ P.exteriorAllowance i (growDegree i) rate (growScale i))
      (max (P.exteriorAllowance 0 axisDegree rate (√2 / holderCoupling))
        (max (P.holderAllowance rate) (sSup (P.exteriorPairCosts A v bP Y₂)))))

open Classical in
/-- **The glued tables**: the allocated damping and two forcing entries on the box,
from the common signed physical margin; its pair tables at distance below
the separation `ρ` of `bS`; elsewhere the actual bound formulas, the base point `x`, the separated
nonlinear table on separated pairs and the exterior pair price; the off-diagonal bound
is the larger of the box bound and `farOffDiagonal`. -/
def StabilityTables.glue (b : StabilityTables) (P : FrozenProfile) (br : ResidualBudget)
    (bf : ForcingBudget) (A : VelocityApproximation) (v : VelocityBudget A) (rate Y Y₂ : ℝ)
    (bS : SeparatedPairBudget) (bP : FarPairBudget) : StabilityTables where
  dampDecay i x := if x ∈ boxRegion Y then damping (.decay i) x else
    P.dampingCoefficient i (decayWeight i) x
  linearDecay i x := if x ∈ boxRegion Y then total (.decay i) x - nonlinear (.decay i) x else
    P.decayLinearBound bf energyThreshold i x
  nonlinearDecay i x := if x ∈ boxRegion Y then nonlinear (.decay i) x else
    decayNonlinearBound br bf P.strainBound energyThreshold i x
  dampAxis x := if x ∈ boxRegion Y then damping .axis x else P.dampingCoefficient 0 axisWeight x
  linearAxis x := if x ∈ boxRegion Y then total .axis x - nonlinear .axis x else
    P.axisLinearBound bf energyThreshold x
  nonlinearAxis x := if x ∈ boxRegion Y then nonlinear .axis x else
    axisNonlinearBound br bf P.strainBound energyThreshold x
  dampGrow i x := if x ∈ boxRegion Y then damping (.grow i) x else
    P.dampingCoefficient i (growWeight i) x
  linearGrow i x := if x ∈ boxRegion Y then total (.grow i) x - nonlinear (.grow i) x else
    P.growLinearBound bf energyThreshold i x
  nonlinearGrow i x := if x ∈ boxRegion Y then nonlinear (.grow i) x else
    growNonlinearBound br bf P.strainBound energyThreshold i x / growScale i
  basePoint i x z := if IsBoxPair Y bS.separation x z then b.basePoint i x z else true
  dampHolder i x z := if IsBoxPair Y bS.separation x z then
    (b.pairEntries P A v rate i x z).1 else
    P.holderDampingCoefficient i x x z
  linearHolder i x z := if IsBoxPair Y bS.separation x z then
    (b.pairEntries P A v rate i x z).2 else
    P.linearHolderBound A v i true x z energyThreshold
  nonlinearHolder i x z := if IsBoxPair Y bS.separation x z then b.nonlinearHolder i x z else
    if IsSeparatedPair bS.separation Y₂ x z then
      bS.nonlinear i x z
    else bP.nonlinear i x z
  offDiagonalBound := max (max (b.boxCap P br bf rate Y)
    (sSup (b.compactPairCosts P A v rate Y bS.separation))) (farOffDiagonal P A v rate Y₂ bP)

where
  damping (w : SupWeight) (x : ℝ^2) :=
    (w.observation P br bf b x).allocatedDamp energyThreshold w.forcingScale rate
  total (w : SupWeight) (x : ℝ^2) :=
    (w.observation P br bf b x).forcing energyThreshold w.forcingScale rate
  nonlinear (w : SupWeight) (x : ℝ^2) :=
    (w.observation P br bf b x).allocatedNonlinear energyThreshold w.forcingScale rate

end Boussinesq.BoundaryBlowup
