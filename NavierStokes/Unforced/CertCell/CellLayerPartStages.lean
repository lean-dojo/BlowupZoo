/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellLayerPartProofs
public import NavierStokes.Unforced.CertCell.AssemblyLinkInitial
public import NavierStokes.Unforced.CertCell.AssemblyOffModes
public import NavierStokes.Unforced.CertCell.AssemblyFormSplit
public import NavierStokes.Unforced.CertCell.CouplingGlobalLeaf

/-!
# The initial state bound, and the parts of the cell layer from eight propositions

After `NavierStokes.Unforced.CertCell.CellLayerPartProofs`, eleven propositions of the cell layer
are open, and here we supply three of them. `Breakdown.CertCell.cellLayerParts_of_stages` leaves
eight: if the propositions on the pair shares, the credit leaves, the residual of each cell, the
tree state, the rows of the tree entry and the gauge hold, then `CellLayerParts` holds. The initial
state bound is `Breakdown.CertCell.initialState_closed`, and the two statements on the unresolved
modes come from the assembly. `Breakdown.CertCell.cellLayerParts_closed` supplies the eight.

## Motivation

After `NavierStokes.Unforced.CertCell.CellLayerPartProofs`, eleven propositions of the cell
layer are open. This module supplies three of them: it proves the initial state bound from two
lemmas of the assembly, and it inserts the proofs of the two statements on the unresolved
modes. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

`InitialStateHolds` says: if every cell has its form bound, the unresolved modes cost
nothing, the exterior is nonnegative, the row shares add up to the row norm, and the credit
leaves and the pair shares are bounded, then the sum of the cell forms, twice the credit
forms and the global form at the state of a perturbation is at most the form value of the
perturbation. The proof here is a composition: the half plane forms split into the cells and
the exterior (`formSplit_holds`), and the terms with the pin values are treated by the
inequality of the global leaf (`globalLeaf`). The second theorem inserts this and the two
off-mode statements into `cellLayerParts_of_cell`.

## Main results

* **all** `Breakdown.CertCell.initialState_closed`: the proposition `InitialStateHolds`.
* **all** `Breakdown.CertCell.cellLayerParts_of_stages`: if the eight propositions
  `InstancePair.PairSharesFromSurrogateProfiles`, `CreditEval.CreditLeavesBoundHolds`,
  `CellResidualFromConditions`, `Assembly.TreeStateHolds`, `Assembly.RowsMatchFieldsHolds`,
  `Assembly.RowsMatchStateOfFieldsHolds`, `Assembly.CellStateInRowRangeHolds` and
  `FieldGaugeParts` hold, then `CellLayerParts` holds.

## Relations

The proofs are `Breakdown.CertCell.Assembly.initialStateHolds_of_split` with
`Breakdown.CertCell.Assembly.formSplit_holds` and `Breakdown.CertCell.Coupling.globalLeaf`, and
`Breakdown.CertCell.cellLayerParts_of_cell` with
`Breakdown.CertCell.Assembly.offModeConditionSound_holds` and
`Breakdown.CertCell.Assembly.offModesVanishHolds`. `Breakdown.CertCell.InitialStateHolds` is
defined in `NavierStokes.Unforced.CertCell.TopStatements`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses `cellLayerParts_of_stages`.

## What stays open

The eight propositions are hypotheses of `cellLayerParts_of_stages`;
`NavierStokes.Unforced.CertCell.CellLayerClosed` proves them.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

/-- The initial state bound follows from the bounds of the cells, of the exterior and of the shares.
This is `InitialStateHolds`: if every cell has its form bound, the unresolved modes cost nothing,
the exterior is nonnegative, the row shares match and the credit leaves and pair shares are bounded,
then `InitialStateBound D R e` holds, so the cell forms, twice the credit forms and the global form
at the state of an admissible tuple add up to at most its value. The proof is
`Assembly.initialStateHolds_of_split` applied to `Assembly.formSplit_holds` and
`Coupling.globalLeaf`. -/
theorem initialState_closed : InitialStateHolds :=
  Assembly.initialStateHolds_of_split Assembly.formSplit_holds Coupling.globalLeaf

/-- If eight propositions of the cell layer hold, then all 25 hold, as the structure
`CellLayerParts`. The eight are `InstancePair.PairSharesFromSurrogateProfiles`,
`CreditEval.CreditLeavesBoundHolds`, `CellResidualFromConditions`, `Assembly.TreeStateHolds`,
`Assembly.RowsMatchFieldsHolds`, `Assembly.RowsMatchStateOfFieldsHolds`,
`Assembly.CellStateInRowRangeHolds` and `FieldGaugeParts`. The proof is `cellLayerParts_of_cell`
applied to `initialState_closed`, `Assembly.offModeConditionSound_holds`,
`Assembly.offModesVanishHolds` and the eight hypotheses. -/
theorem cellLayerParts_of_stages (hPair : InstancePair.PairSharesFromSurrogateProfiles)
    (hCredit : CreditEval.CreditLeavesBoundHolds) (hRes : CellResidualFromConditions) (hTree : Assembly.TreeStateHolds)
    (hRF : Assembly.RowsMatchFieldsHolds) (hRS : Assembly.RowsMatchStateOfFieldsHolds)
    (hSI : Assembly.CellStateInRowRangeHolds) (hFG : FieldGaugeParts) : CellLayerParts :=
  cellLayerParts_of_cell initialState_closed hPair hCredit Assembly.offModeConditionSound_holds
    Assembly.offModesVanishHolds hRes hTree hRF hRS hSI hFG

end CertCell

end Breakdown
