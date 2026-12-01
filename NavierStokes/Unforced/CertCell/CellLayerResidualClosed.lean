/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellLayerPartStages
public import NavierStokes.Unforced.CertCell.AssemblyResidual
public import NavierStokes.Unforced.CertCell.AssemblyPiecesFinite
public import NavierStokes.Unforced.CertCell.AssemblyAllocationSplit
public import NavierStokes.Unforced.CertCell.AssemblyBandIntegrable
public import NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf
public import NavierStokes.Unforced.CertCell.AssemblyRowShareStacked
public import NavierStokes.Unforced.CertCell.AssemblyRowRemoval
public import NavierStokes.Unforced.CertCell.AssemblyTailGain
public import NavierStokes.Unforced.CertCell.AssemblyTopBound
public import NavierStokes.Unforced.CertCell.TailPointwise

/-!
# The residual bound of each cell from the stages of the assembly

The form of a cell is an energy part plus a residual, which the assembly bounds in stages that we
compose here. The main result is `Breakdown.CertCell.cellResidualFromConditions_of`: if five stages
hold, among them `Assembly.PotentialStageHolds` and `Assembly.EliminationStageHolds`, then every
cell has the residual bound under the assembly conditions (`CellResidualFromConditions`). The other
stages are proved in their modules and passed to
`Breakdown.CertCell.Assembly.cellResidual_of_conditions`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the five stages.

## Motivation

The form of a cell is an energy part plus a residual. The residual bound of a cell says that
the residual form, evaluated at the state of a perturbation, is paid by the densities of the
perturbation on the cell. The assembly proves it in stages. This module composes the stages.
It serves the cell layer, which derives the coercive estimate of an extended certificate
from a cell system (question `unforced`).

## The idea

The assembly entry of a cell splits the residual form into a potential part, a pairing part,
a row part and a top part, with source terms that couple the cell variables to the profiles
of the labels in the band of the cell. Four stage inequalities bound the four parts for every
perturbation, and the elimination stage says that the residual form is at most their
combination for every state in the row range. The module applies `cellResidual_of_conditions`
to the proofs that are available here (the row stage from its two parts, the tail stage from
the tail absorption and the tail gain, the top bound, the finiteness of the pieces, the
allocation split, the regularity of the fields, the integrability of the band profile) and
leaves five propositions as hypotheses.

## Main results

* **all** `Breakdown.CertCell.cellResidualFromConditions_of`: if `Assembly.PotentialStageHolds`,
  `Assembly.RowMomentExpansionHolds`, `Assembly.PairingStageHolds`,
  `Assembly.EliminationStageHolds` and `Assembly.BandProfileTurnedHolds` hold, then
  `CellResidualFromConditions` holds: for all data with a finite negative form, the assembly
  conditions and cell states in the row range, every cell `K` satisfies
  `IsResidualFormBound D R K (R.cellForm K − energyLeafForm D R K)`.

## Relations

The proof is `Breakdown.CertCell.Assembly.cellResidual_of_conditions` with
`Breakdown.CertCell.Assembly.rowStage_of_parts`, `Breakdown.CertCell.Assembly.tailStage_of_parts`,
`Breakdown.CertCell.Assembly.topBound_of`, `Breakdown.CertCell.Assembly.trueFieldRegularHolds` and
`Breakdown.CertCell.velocitySixthIntegral_closed`. `Breakdown.CertCell.CellResidualFromConditions`
is defined in `NavierStokes.Unforced.CertCell.CellLayerStatements`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the five propositions.

## What stays open

The five propositions are hypotheses here; `NavierStokes.Unforced.CertCell.CellLayerClosed`
and `NavierStokes.Unforced.CertCell.AssemblyEliminationStage` prove them. The assembly
conditions are conditions on the entries of a cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

/-- Five stages of the assembly give the residual bound of every cell. If
`Assembly.PotentialStageHolds`, `Assembly.RowMomentExpansionHolds`, `Assembly.PairingStageHolds`,
`Assembly.EliminationStageHolds` and `Assembly.BandProfileTurnedHolds` hold, then
`CellResidualFromConditions` holds: for data with a finite negative form, the assembly conditions
and cell states in the row range, every cell `K` satisfies `IsResidualFormBound D R K (R.cellForm K
- energyLeafForm D R K)`. The proof is `Assembly.cellResidual_of_conditions` applied to these five
and to the stages proved elsewhere, among them `Assembly.rowStage_of_parts`,
`Assembly.tailStage_of_parts` and `Assembly.topBound_of`. -/
theorem cellResidualFromConditions_of (hP : Assembly.PotentialStageHolds) (hM : Assembly.RowMomentExpansionHolds)
    (hQ : Assembly.PairingStageHolds) (hE : Assembly.EliminationStageHolds) (hBT : Assembly.BandProfileTurnedHolds) :
    CellResidualFromConditions :=
  fun D R A P T W hN hc hs h hS => Assembly.cellResidual_of_conditions Assembly.cellPiecesFiniteHolds
    Assembly.allocationSplitHolds Assembly.trueFieldRegularHolds Assembly.bandProfileIntegrable_holds hP hQ
    (Assembly.rowStage_of_parts Assembly.rowShareStacked_holds Assembly.rowRemoval) hM
    (Assembly.tailStage_of_parts TailBand.tailAbsorption Assembly.tailGainHolds)
    (Assembly.topBound_of velocitySixthIntegral_closed) hE hBT D R A P T W hN hc hs h hS

end CertCell

end Breakdown
