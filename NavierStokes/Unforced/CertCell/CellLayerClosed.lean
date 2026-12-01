/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellLayerResidualClosed
public import NavierStokes.Unforced.CertCell.RowsMatchBridge
public import NavierStokes.Unforced.CertCell.RowsMatchTrace
public import NavierStokes.Unforced.CertCell.PressureStripFlipLinks
public import NavierStokes.Unforced.CertCell.AssemblyPairingStage
public import NavierStokes.Unforced.CertCell.AssemblyEliminationStage
public import NavierStokes.Unforced.CertCell.AssemblyBandTurned
public import NavierStokes.Unforced.CertCell.AssemblyTreeState
public import NavierStokes.Unforced.CertCell.AssemblyCellRange
public import NavierStokes.Unforced.CertCell.RowsMatchAssemble
public import NavierStokes.Unforced.CertCell.GaugeKeyConj
public import NavierStokes.Unforced.CertCell.GaugeKeyRealLabel
public import NavierStokes.Unforced.CertCell.GaugePlanePair
public import NavierStokes.Unforced.CertCell.GaugePlaneOdd
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLink
public import NavierStokes.Unforced.CertCell.CreditLeavesBound
public import NavierStokes.Unforced.CertCell.InstancePairSurrogateClosed
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionDeactSplit
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestDeact
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionActuator
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionAllowance
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansion
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRest
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLongPiece
public import NavierStokes.Unforced.CertCell.AssemblyPotentialLink
public import NavierStokes.Unforced.CertCell.AssemblyPotentialEps
public import NavierStokes.Unforced.CertCell.SideTraceMatch
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import NavierStokes.Unforced.CertCell.HeightStripTrace
public import NavierStokes.Unforced.CertCell.ModeHeightDerivative
public import NavierStokes.Unforced.FracCell.CornerIndependenceParts
public import NavierStokes.Unforced.CertCell.ModePlaneDerivatives
public import NavierStokes.Unforced.CertCell.PressureModeDerivative
public import NavierStokes.Unforced.CertCell.PressureModeIntegrable
public import NavierStokes.Unforced.CertCell.PressurePlaneFlip
public import NavierStokes.Unforced.CertCell.PotentialConstant
public import NavierStokes.Unforced.CertCell.PotentialShift
public import NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential
public import NavierStokes.Unforced.CertCell.HarmonicPressureSquare
public import NavierStokes.Unforced.CertCell.HarmonicPressureFlip
public import NavierStokes.Unforced.CertCell.StripDataFlipAxis
public import NavierStokes.Unforced.CertCell.CornerDataFlipAxis
public import NavierStokes.Unforced.CertCell.ModeAxisIntegrable
public import NavierStokes.Unforced.CertCell.ModeAxisPlainIntegrable
public import NavierStokes.Unforced.CertCell.AssemblyTiedParts
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.HarmonicSideData
public import NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice
public import NavierStokes.Unforced.CertCell.ClassSupportLinks
public import NavierStokes.Unforced.CertCell.ModeOffLattice
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor
public import NavierStokes.Unforced.CertCell.LabelArithmetic
public import NavierStokes.Unforced.CertCell.PeriodicSecondOrder
public import NavierStokes.Unforced.CertCell.VelocitySixthIntegral
public import NavierStokes.Unforced.CertCell.SixthPower
public import NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity
public import NavierStokes.Unforced.CertCell.AssemblyPressureFlip
public import NavierStokes.Unforced.CertCell.HarmonicCornerData

/-!
# The coercive clause of the extended certificate from the cell hypothesis

The propositions of the cell layer are proved in separate modules, and here the proofs are fed into
each other, so that none of them is left as a hypothesis. The result is
`Breakdown.CertCell.extendedCoerciveClause_closed`: if the data satisfy `CellHypothesis`, the shape
facts, the entry conditions and six further hypotheses, then
`CoerciveWeak.ExtendedCoerciveClause D.cert` holds. `Breakdown.CertCell.cellLayerParts_closed`
proves the structure `CellLayerParts` of the 25 propositions of the layer.
`Breakdown.CellLayerSystem.coerciveClause_of_parts` of
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose` calls the theorem for a cell system.

## Motivation

This module ends the folder. Every proposition of the cell layer has been stated in a
statements module and proved in a module of its own. Here the proofs are fed into each other,
and the result is stated without any of these propositions as a hypothesis: for data that
satisfy the cell hypothesis, the coercive clause of the extended certificate holds. It is the
main step of the chain from a cell system to an extended certificate (question `unforced`).

## The idea

`CellLayerParts` is a structure of 25 propositions, the lemmas of the plan of the cell layer.
The module proves the ones that were still open in terms of others: the bound of the credit
leaves, the row moment expansion, the potential stage, the pairing stage, the turned band
profile, the trace facts on the plane `z = 0` up to the axis, and the gauge statement. With
them it proves the residual bound of each cell and so all 25 parts. The clause then follows
from the composition of `NavierStokes.Unforced.CertCell.CellLayerJunctions`: the integrals of
the densities of a perturbation are `4π` times forms on the half plane; each cell bounds its
part by a quadratic form of finitely many numbers; the tree certificate shows that the sum of
these forms is nonnegative; this gives the rest inequality `RowRestClause`, and the extended
coercive theorem of the certificate folder gives the clause.

## Main results

* **all** `Breakdown.CertCell.extendedCoerciveClause_closed`: let `D`, `X`, `R`, `T`, `e` satisfy
  `CellHypothesis D X R T e`, let `GivenShape.ShapeValuesFacts D` hold, and let `Y` satisfy
  `CellLayerEntryConditions D R T e Y`. Assume that the radii of the adjoint set are
  nonnegative, that `weightFn ≤ weightMax`, that the squared norms of the actuators over a
  period add up to at most `actuatorBound²`, that the piece weights are admissible for the
  model with constants `epsSup`, `epsGradSup`, `ratio`, and that
  `√((1 + epsSup + epsGradSup/√weight)²/c + ratio/cμ)/√c ≤ coerciveL2` and
  `√(pinWeight/c) ≤ coercivePin`, with `c = D.coercivity`. Then
  `CoerciveWeak.ExtendedCoerciveClause D.cert` holds.
* **all** `Breakdown.CertCell.cellLayerParts_closed`: the structure `CellLayerParts` holds; all
  25 propositions of the cell layer are proved.
* **all** `Breakdown.CertCell.creditLeavesBound_closed`,
  `Breakdown.CertCell.rowMomentExpansion_closed`, `Breakdown.CertCell.potentialStage_closed`,
  `Breakdown.CertCell.pairingStage_closed`, `Breakdown.CertCell.bandProfileTurned_closed`: five
  propositions of the assembly, each from the proofs of its parts.
* **all** `Breakdown.CertCell.planeFlipStrip_closed`, `Breakdown.CertCell.planeFlipCorner_closed`,
  `Breakdown.CertCell.planeTraceFacts_closed`: the behaviour of strip moments, corner moments and
  pressure moments on the plane `z = 0` under the reflection, for every perturbation.
* **all** `Breakdown.CertCell.fieldGauge_closed`: the proposition `FieldGaugeParts`: for every
  tree entry whose gauge values satisfy their conditions, `T.FieldGaugeHolds`.

## Relations

The module imports 52 modules of the folder and uses their end theorems, among them
`Breakdown.CertCell.cellLayerParts_of_stages`, `Breakdown.CertCell.cellResidualFromConditions_of`,
`Breakdown.CertCell.Assembly.treeState_holds`,
`Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` and
`Breakdown.CertCell.extendedCoerciveClause_of_parts`.
`Breakdown.CellLayerSystem.coerciveClause_of_parts`
(`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`) calls
`extendedCoerciveClause_closed` with the first six conditions of a cell system. Modules of
`CellReduction` also import this module for the shape statements that it brings along.

## What stays open

The theorem is an implication for given data. The cell hypothesis, the shape facts, the entry
conditions and the six further hypotheses are conditions on the data of a cell system, and no
such data are in the library. The clause is one of the 82 conditions of an extended
certificate; the others are treated in the folder `CellReduction`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

/-- Twice the sum of the credit forms of the patches is at most the sum of the credit shares of the
cells. This is `CreditEval.CreditLeavesBoundHolds`, stated for a valid mesh, a mode class,
`CreditEvalConditions` and every perturbation. The proof is `creditLeavesBound` applied to
`creditPatchBound_closed` and `creditEvalMatches_closed`. -/
theorem creditLeavesBound_closed : CreditEval.CreditLeavesBoundHolds :=
  creditLeavesBound creditPatchBound_closed creditEvalMatches_closed

/-- The error of the row moment expansion is paid by the leak, box, band and `κ` terms of the cell.
This is `Assembly.RowMomentExpansionHolds`: under the conditions on the entries, for every cell
tuple the inverse weighted square of `rowMoment - rowVector - tailRow` for `leakGram`, plus
`pairSlackAmount` of the resolved modes, is at most `rowLeakAmount + boxAmount + bandAllowance +
rowKappaCost * kappaSq`. The proof is `Assembly.rowMomentExpansion_of_parts` applied to its nine
parts: the row identity, the bounds of the five pieces, the two splits and `Assembly.rowCombine`. -/
theorem rowMomentExpansion_closed : Assembly.RowMomentExpansionHolds :=
  Assembly.rowMomentExpansion_of_parts Assembly.rowIdentity_holds Assembly.freqPieceBound_holds
    Assembly.errorPieceBound_holds Assembly.longPieceBound_holds Assembly.deactSplit_holds
    Assembly.deactPieceBound_holds Assembly.actuatorPieceBound_holds Assembly.allowanceSplit_holds
    Assembly.rowCombine

/-- The potential stage of the assembly holds under `PotentialConditions`: this is
`Assembly.PotentialStageHolds`. For every cell tuple, the kept potential form at the cell state,
plus the band terms and the leak, box, band, credit and slack amounts, minus the tail costs, is at
most `resolvedAmount + offChargeAmount + stretchAmount - (energyBudget + tailCredit)`. The proof is
`Assembly.potentialStageHolds_of_epsResolved` applied to `Assembly.epsResolvedStage_holds`. -/
theorem potentialStage_closed : Assembly.PotentialStageHolds :=
  Assembly.potentialStageHolds_of_epsResolved Assembly.epsResolvedStage_holds

theorem planeFlipStrip_closed : PlaneFlipFacts.StripDataFlipAxisHolds :=
  SideTrace.stripDataFlipAxis planeDataFlip_closed SideTrace.heightStripTrace SideTrace.sideTraceMatch
    modeHeightDeriv_closed (SideTrace.modeAxisIntegrable Bridge.secondDerivEnergyIdentity)
    (SideTrace.modeAxisPlainIntegrable Bridge.secondDerivEnergyIdentity)
    (SideTrace.modePlaneDerivs Bridge.secondDerivEnergyIdentity)

/-- A corner moment on the plane `z = 0` of a reflected mode is that of the mode up to the sign
`frameSign a`. This is `PlaneFlipFacts.CornerDataFlipAxisHolds`, for every perturbation whose
symmetry class contains the reflection `z ↦ -z`, also when the other radius of the corner is `0`.
The proof is `SideTrace.cornerDataFlipAxis` applied to the flip of the modes, the flip and the trace
of corner moments, `SideTrace.sideTraceMatch`, `modeHeightDeriv_closed`, the integrability of the
modes up to the axis and their weak derivatives away from it. -/
theorem planeFlipCorner_closed : PlaneFlipFacts.CornerDataFlipAxisHolds :=
  SideTrace.cornerDataFlipAxis Bridge.modeFlip Bridge.cornerFlip Bridge.cornerTrace SideTrace.sideTraceMatch
    modeHeightDeriv_closed (SideTrace.modeAxisIntegrable Bridge.secondDerivEnergyIdentity)
    (SideTrace.modeAxisPlainIntegrable Bridge.secondDerivEnergyIdentity)
    (SideTrace.modePlaneDerivs Bridge.secondDerivEnergyIdentity)

/-- The structure `PlanePairInternal.PlaneTraceFacts` of eight facts about the plane `z = 0` holds.
They are the lift of time harmonics, the periodic second order of a perturbation, the flips of
strip, corner and pressure strip moments, the shift of a potential, and the square integrability and
the reflection symmetry of the harmonics of a pressure. The proof gives each field by its theorem,
among them `planeFlipStrip_closed`, `planeFlipCorner_closed` and `SideTrace.pressureStripFlip`. -/
theorem planeTraceFacts_closed : PlanePairInternal.PlaneTraceFacts :=
  ⟨CellCalculus.harmonicLift_holds, periodicSecondOrder_closed, planeFlipStrip_closed, planeFlipCorner_closed,
    SideTrace.pressureStripFlip SideTrace.pressureModeDeriv SideTrace.pressureModeIntegrable
      (SideTrace.pressurePlaneFlip SideTrace.potentialConstant) SideTrace.heightStripTrace SideTrace.sideTraceMatch,
    SideTrace.potentialShift,
    SideTrace.harmonicPressureSquare, SideTrace.harmonicPressureFlip⟩

/-- Every tree entry with valid gauge values satisfies the gauge statement
`TreeEntry.FieldGaugeHolds`. This is the proposition `FieldGaugeParts`, where valid means
`GaugeKeyValues.Conditions`. The proof is `TreeEntry.fieldGaugeHolds_of` with
`TreeEntry.fieldKeyConj_holds`, `TreeEntry.fieldRealLabelZero_holds`,
`TreeEntry.fieldPlanePairZero_of` applied to `planeTraceFacts_closed`, and
`TreeEntry.fieldPlaneOddZero_of` applied to `planeFlipStrip_closed`, `planeFlipCorner_closed`,
`CellCalculus.harmonicLift_holds` and `periodicSecondOrder_closed`. -/
theorem fieldGauge_closed : FieldGaugeParts := fun _ _ T hG =>
  T.fieldGaugeHolds_of hG T.fieldKeyConj_holds (TreeEntry.fieldRealLabelZero_holds T)
    (TreeEntry.fieldPlanePairZero_of planeTraceFacts_closed T)
    (TreeEntry.fieldPlaneOddZero_of planeFlipStrip_closed planeFlipCorner_closed CellCalculus.harmonicLift_holds
      periodicSecondOrder_closed T)

/-- The pairing stage of the assembly holds under `PairingConditions`: this is
`Assembly.PairingStageHolds`. For every cell tuple, the kept pairing form at the cell state plus its
band term is at most `pairShare`, plus the pairing costs times `tailStrainSq` over the resolved
modes, plus `pairingLeakAmount`. The proof is `Assembly.pairingStageHolds_of_lowTailSplit` applied
to `Assembly.lowTailSplit_holds` and to the orthogonality of a projection residual,
`proj_orth_of_sq`. -/
theorem pairingStage_closed : Assembly.PairingStageHolds :=
  Assembly.pairingStageHolds_of_lowTailSplit Assembly.lowTailSplit_holds
    (fun Kb hK B hB Q F hFm hFi => Assembly.Internal.PotentialTails.proj_orth_of_sq Kb hK B hB Q F hFm hFi)

theorem bandProfileTurned_closed : Assembly.BandProfileTurnedHolds :=
  Assembly.bandProfileTurned_holds periodicSecondOrder_closed CellCalculus.harmonicLift_holds

/-- All 25 propositions of the cell layer hold, with no statement left as a hypothesis. The proof is
`cellLayerParts_of_stages` applied to the pair shares, `creditLeavesBound_closed`, the residual
bound of each cell (`cellResidualFromConditions_of` with the potential stage, the row moment
expansion, the pairing and elimination stages and the turned band profile),
`Assembly.treeState_holds`, the three statements on the rows of the tree entry and
`fieldGauge_closed`. -/
theorem cellLayerParts_closed : CellLayerParts :=
  cellLayerParts_of_stages InstancePair.pairSharesFromSurrogateProfiles_holds creditLeavesBound_closed
    (cellResidualFromConditions_of potentialStage_closed rowMomentExpansion_closed pairingStage_closed
      Assembly.eliminationStage_holds bandProfileTurned_closed)
    Assembly.treeState_holds
    (Assembly.rowsMatchFieldsHolds_of_lift planeTraceFacts_closed periodicSecondOrder_closed CellCalculus.harmonicLift_holds
      (fun D => Assembly.harmonicTraceIndependence_of_lift periodicSecondOrder_closed CellCalculus.harmonicLift_holds D))
    Assembly.rowsMatchStateOfFields_holds Assembly.cellStateInRowRange_holds
    fieldGauge_closed

section Closure

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- For data that satisfy the cell hypothesis, the coercive clause of the extended certificate
holds. Besides `CellHypothesis D X R T e`, the hypotheses are `GivenShape.ShapeValuesFacts D`,
`CellLayerEntryConditions D R T e Y`, nonnegative radii of the adjoint set, `weightFn ≤ weightMax`,
the bound of the actuators by `actuatorBound²`, admissible weights for the model, and the two
inequalities for `coerciveL2` and `coercivePin`; the conclusion is
`CoerciveWeak.ExtendedCoerciveClause D.cert`. The proof is `extendedCoerciveClause_of_parts` applied
to `cellLayerParts_closed`. -/
theorem extendedCoerciveClause_closed (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R) (e : ℝ) (h : CellHypothesis D X R T e)
    (hT : GivenShape.ShapeValuesFacts D) (Y : CellLayerEntries D R T) (hY : CellLayerEntryConditions D R T e Y)
    (hrad : ∀ j ∈ D.cert.adjointSet, 0 ≤ D.cert.radius j)
    (hwup : ∀ y, D.cert.weightFn y ≤ D.cert.weightMax)
    (hnorm : ∑ i, periodLIntegral (fun σ y => ‖D.cert.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (D.cert.actuatorBound ^ 2))
    {epsSup epsGradSup ratio : ℝ}
    (hm : ∀ q ∈ D.cert.params, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn (D.cert.model q) (D.modelHess q) D.cert.weight epsSup epsGradSup ratio)
    (hL2 : Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt D.cert.weight) ^ 2 / D.coercivity
      + ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2)
    (hPin : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin) :
    CoerciveWeak.ExtendedCoerciveClause D.cert :=
  extendedCoerciveClause_of_parts cellLayerParts_closed D X R T e h hT Y hY hrad hwup hnorm hm hL2 hPin

end Closure

end CertCell

end Breakdown
