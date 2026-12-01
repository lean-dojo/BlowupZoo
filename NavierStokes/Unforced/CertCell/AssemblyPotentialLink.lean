/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf
public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLink
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModel
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusLong
public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharpLink
public import NavierStokes.Unforced.CertCell.AssemblyPotentialStage
public import NavierStokes.Unforced.CertCell.AssemblyPotentialStageTail
public import NavierStokes.Unforced.CertCell.AssemblyPotentialTails
public import NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage
public import NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargePartsCore
public import NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargeCore

/-!
# The potential stage, composed from its thirteen parts

On one cell the potential stage bounds the kept potential form and the band terms by the densities
of the resolved modes, the charges of the unresolved modes and the stretch term. The main result is
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsResolved`: if `EpsResolvedStageHolds` holds,
then `PotentialStageHolds` holds, and the other twelve parts are supplied here.
`Breakdown.CertCell.potentialStage_closed` in `NavierStokes.Unforced.CertCell.CellLayerClosed`
applies it to `Breakdown.CertCell.Assembly.epsResolvedStage_holds`.

## Motivation

The potential stage bounds, on one cell, the kept potential form of the cell state and the
terms of the band by the densities of the resolved modes, the charges of the unresolved
modes and the stretch term. Its proof is split into thirteen propositions. This module
feeds their proofs into each other. It serves the cell layer (question `unforced`), in the
assembly of the form of one cell.

## The idea

The stretch term of the cell is expanded as a double sum over modes and split along the
part of each resolved mode that the state describes. The term between two such parts is
replaced by the polynomial model of the given field, with the errors charged to the modes
(model stage). The cross terms with tails, with deactivated partners and with the band are
treated by the tail, group and band terms. The part of the stretch term that involves no
state is bounded pointwise by charges (sharp stage). The charges are compared with the entry
charges of the cell (charge stage), and the leaf inequality accounts for the densities of
the resolved modes. A last proposition adds the inequalities. The module also closes the
model stage from its pointwise form and the two statements on frames and on the torus.

## Main results

* **all** `Breakdown.CertCell.Assembly.potentialStageHolds_of_epsResolved`: the proposition
  `EpsResolvedStageHolds` gives `PotentialStageHolds`.
* **all** `Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge`: the same from
  `EpsResolvedStageHolds`, `GroupStageHolds` and `ChargeStageHolds`.
* **all** `Breakdown.CertCell.Assembly.potentialStageHolds_of`: the same from
  `StretchExpansionHolds`, `SharpStageHolds`, `EpsResolvedStageHolds`, `GroupStageHolds` and
  `ChargeStageHolds`.
* **all** `Breakdown.CertCell.Assembly.modelStageHolds`: the proposition `ModelStageHolds`.
* **all** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusLongStatement_holds`: the
  proposition `Internal.ModelPart.TorusLongStatement`, from the bound `long_class_bound` of
  the long part.

## Relations

The composition is `Breakdown.CertCell.Assembly.potentialStage_of_parts` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`. The parts come from
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLink`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpLink`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModel`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialTails`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialStage`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargeCore`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies
`Breakdown.CertCell.Assembly.potentialStageHolds_of_epsResolved` to
`Breakdown.CertCell.Assembly.epsResolvedStage_holds`.

## What stays open

The conclusion `PotentialStageHolds` is an implication from `PotentialConditions` and the
regularity of the data, which a cell system supplies. One part, `EpsResolvedStageHolds`, is
still a hypothesis of the last theorem here; it is proved in
`NavierStokes.Unforced.CertCell.AssemblyPotentialEps`.
-/

@[expose] public section

namespace Breakdown.CertCell.Assembly

/-- The inequality on the torus for the long part of the given field holds. This is
`Breakdown.CertCell.Assembly.Internal.ModelPart.TorusLongStatement`: given `TorusFacts`, for
integrable matrix functions `Sl`, `Gl` on the torus with pointwise bounds `lS`, `lG` whose stretch
matrix has zero Fourier coefficient at every label `α` with `|α.1| ≤ 2N`, the sum of the forms of
these coefficients at `X ι`, `X ι'` over `Rs × Rs` plus twice the sum at `X ι`, `W ι'` over `Rs × T`
is at least minus the stated charges of `X` and `W`. The proof is
`Breakdown.CertCell.Assembly.Internal.ModelPart.LongPart.long_class_bound` with the arguments passed
through. -/
theorem Internal.ModelPart.torusLongStatement_holds : Internal.ModelPart.TorusLongStatement :=
  fun hT _m hm _Rs _T Sl Gl iSl iGl _lS _lG _L _ℓ _β N h1 h2 h3 h4 h5 hb hs X W =>
    Internal.ModelPart.LongPart.long_class_bound hT hm Sl Gl iSl iGl N h1 h2 h3 h4 h5 hb hs X W

/-- The stretch terms of a cell are bounded below by their polynomial model minus error charges.
This is `Breakdown.CertCell.Assembly.ModelStageHolds`: for regular data whose cell states lie in the
class `S`, under `PotentialConditions` and `LowTailSplit`, the model terms of the upper profiles
minus the own and partner charges of the model errors are at most the four terms of `trueStretch`
that contain the upper profiles. The proof is
`Breakdown.CertCell.Assembly.Internal.ModelPart.modelStage_of_point` applied to the pointwise
statement `Breakdown.CertCell.Assembly.Internal.ModelPart.point_model_stage`, to
`Breakdown.CertCell.Assembly.Internal.torusFacts` and to
`Breakdown.CertCell.Assembly.Internal.frameFacts`. -/
theorem modelStageHolds : ModelStageHolds :=
  Internal.ModelPart.modelStage_of_point
    (fun hT hF => Internal.ModelPart.point_model_stage hT Internal.ModelPart.torusLongStatement_holds hF)
    Internal.torusFacts Internal.frameFacts

/-- The potential stage holds if five of its thirteen parts hold. From `StretchExpansionHolds`,
`SharpStageHolds`, `EpsResolvedStageHolds`, `GroupStageHolds` and `ChargeStageHolds` we get
`Breakdown.CertCell.Assembly.PotentialStageHolds`. The proof is
`Breakdown.CertCell.Assembly.potentialStage_of_parts`, with the other eight parts supplied by
`Breakdown.CertCell.Assembly.lowTailSplit_holds`, `Breakdown.CertCell.Assembly.leafSplit_holds`,
`Breakdown.CertCell.Assembly.stretchSplit`, `Breakdown.CertCell.Assembly.modelStageHolds`,
`Breakdown.CertCell.Assembly.tailCrossStage_holds`,
`Breakdown.CertCell.Assembly.tailHighStage_holds`,
`Breakdown.CertCell.Assembly.splitIdentities_holds` and
`Breakdown.CertCell.Assembly.potentialAssembly_holds`. -/
theorem potentialStageHolds_of (hSE : StretchExpansionHolds) (hSh : SharpStageHolds)
    (hEps : EpsResolvedStageHolds) (hGr : GroupStageHolds) (hCh : ChargeStageHolds) : PotentialStageHolds :=
  potentialStage_of_parts lowTailSplit_holds leafSplit_holds hSE stretchSplit hSh hEps modelStageHolds
    tailCrossStage_holds hGr hCh tailHighStage_holds splitIdentities_holds potentialAssembly_holds

/-- The potential stage holds if three of its thirteen parts hold. From `EpsResolvedStageHolds`,
`GroupStageHolds` and `ChargeStageHolds` we get `Breakdown.CertCell.Assembly.PotentialStageHolds`.
The proof is `Breakdown.CertCell.Assembly.potentialStageHolds_of` applied to
`Breakdown.CertCell.Assembly.stretchExpansionHolds` and
`Breakdown.CertCell.Assembly.sharpStageHolds`. -/
theorem potentialStageHolds_of_epsGroupCharge (hEps : EpsResolvedStageHolds) (hGr : GroupStageHolds)
    (hCh : ChargeStageHolds) : PotentialStageHolds :=
  potentialStageHolds_of stretchExpansionHolds sharpStageHolds hEps hGr hCh

/-- The potential stage holds if the stage of the model errors on the resolved modes holds. From
`Breakdown.CertCell.Assembly.EpsResolvedStageHolds` we get
`Breakdown.CertCell.Assembly.PotentialStageHolds`: for regular data with finite pieces whose cell
states lie in the class `S`, under `PotentialConditions`, the kept potential form at the cell state
plus the band terms, minus the tail costs, plus the leak, box, allowance, credit and slack amounts
is at most `resolvedAmount + offChargeAmount + stretchAmount - (energyBudget + tailCredit)`. The
proof is `Breakdown.CertCell.Assembly.potentialStageHolds_of_epsGroupCharge` applied to
`Breakdown.CertCell.Assembly.groupStageHolds` and `Breakdown.CertCell.Assembly.chargeStageHolds`. -/
theorem potentialStageHolds_of_epsResolved (hEps : EpsResolvedStageHolds) : PotentialStageHolds :=
  potentialStageHolds_of_epsGroupCharge hEps groupStageHolds chargeStageHolds

end Breakdown.CertCell.Assembly
