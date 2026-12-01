/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCellBound
public import NavierStokes.Unforced.FracCell.LocalFormBound
public import NavierStokes.Unforced.FracCell.EnergyAssembly
public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.FormulaRepresents
public import NavierStokes.Unforced.FracCell.FormulaPolar
public import NavierStokes.Unforced.FracCell.FormulaRowY
public import NavierStokes.Unforced.FracCell.FormulaFar
public import NavierStokes.Unforced.FracCell.StCoordsProof
public import NavierStokes.Unforced.FracCell.ShiftedRealReduction
public import NavierStokes.Unforced.FracCell.ConjugateData
public import NavierStokes.Unforced.FracCell.PlaneDeleted
public import NavierStokes.Unforced.FracCell.RelationsHold
public import NavierStokes.Unforced.FracCell.RelTrace
public import NavierStokes.Unforced.FracCell.RelZeroMode
public import NavierStokes.Unforced.FracCell.RelRadialSide
public import NavierStokes.Unforced.FracCell.RelAxis
public import NavierStokes.Unforced.FracCell.ShiftedParam
public import NavierStokes.Unforced.FracCell.TrueParam
public import NavierStokes.Unforced.FracCell.ParamRecover
public import NavierStokes.Unforced.FracCell.StrainFace
public import NavierStokes.Unforced.FracCell.StFormulaProof
public import NavierStokes.Unforced.FracCell.CellMatrixBound
public import NavierStokes.Unforced.FracCell.FormulaQuadratic
public import NavierStokes.Unforced.FracCell.FormulaNear
public import NavierStokes.Unforced.FracCell.FormulaSynthesis
public import NavierStokes.Unforced.FracCell.EnergyPair
public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.ModeRadialLine
public import NavierStokes.Unforced.FracCell.ModeHeightLine
public import NavierStokes.Unforced.FracCell.ProjCompose
public import NavierStokes.Unforced.FracCell.LowStrainExpansion
public import NavierStokes.Unforced.FracCell.LowVelocityExpansion
public import NavierStokes.Unforced.FracCell.CellSharpBound
public import NavierStokes.Unforced.FracCell.SharpCore
public import NavierStokes.Unforced.FracCell.SharpTargetSquare
public import NavierStokes.Unforced.FracCell.FormulaYLinear
public import NavierStokes.Unforced.FracCell.GaugeShiftOf
public import NavierStokes.Unforced.FracCell.SharpBoundCore
public import NavierStokes.Unforced.FracCell.SharpCoefTail
public import NavierStokes.Unforced.FracCell.MeshAssembly
public import NavierStokes.Unforced.FracCell.MeshFar
public import NavierStokes.Unforced.FracCell.MeshTail
public import NavierStokes.Unforced.FracCell.MeshRowFar
public import NavierStokes.Unforced.FracCell.MeshFluxRadial
public import NavierStokes.Unforced.FracCell.MeshFluxHeight
public import NavierStokes.Unforced.FracCell.SharpModeExpansionRegular
public import NavierStokes.Unforced.FracCell.RowModeUnfolded
public import NavierStokes.Unforced.FracCell.RowCircleSeries
public import NavierStokes.Unforced.FracCell.SharpMxThirdSeries
public import NavierStokes.Unforced.FracCell.SharpMxGradSeries
public import NavierStokes.Unforced.FracCell.StrainFaceGuarded
public import NavierStokes.Unforced.FracCell.AxisGradModeIntegrable
public import NavierStokes.Unforced.FracCell.SharpYClassCrossAe
public import NavierStokes.Unforced.FracCell.SharpMxWaveCross
public import NavierStokes.Unforced.FracCell.LayoutRowValue
public import NavierStokes.Unforced.FracCell.MeshStreamPlane
public import NavierStokes.Unforced.FracCell.MeshRootZero
public import NavierStokes.Unforced.FracCell.MeshEdgeJump
public import NavierStokes.Unforced.FracCell.MeshMomentLinear

public import NavierStokes.Unforced.FracCell.CanonicalInputs
public import NavierStokes.Unforced.FracCell.EnergyClass
public import NavierStokes.Unforced.FracCell.EnergyHeight
public import NavierStokes.Unforced.FracCell.EnergyRadial
public import NavierStokes.Unforced.FracCell.EnergyAngular
public import NavierStokes.Unforced.FracCell.AngularFrame
public import NavierStokes.Unforced.FracCell.EnergyTop
public import NavierStokes.Unforced.FracCell.RelRadialCoef
public import NavierStokes.Unforced.FracCell.RelHeightCoef
public import NavierStokes.Unforced.FracCell.RelTurn
public import NavierStokes.Unforced.FracCell.RelHeightSide
public import NavierStokes.Unforced.FracCell.RelSideSplit
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCell.ModeGradSquare
public import NavierStokes.Unforced.FracCell.ModeVelSquare
public import NavierStokes.Unforced.FracCell.ResolvedEnergyCore
public import NavierStokes.Unforced.FracCell.StAngularMode
public import NavierStokes.Unforced.FracCell.MeshFarRegular
public import NavierStokes.Unforced.FracCell.AngularMode
public import NavierStokes.Unforced.FracCell.AxisFlux
public import NavierStokes.Unforced.FracCell.AxisModeIntegrable
public import NavierStokes.Unforced.FracCell.ModeRectIntegrable
public import NavierStokes.Unforced.FracCell.ModeSquareIntegrable
public import NavierStokes.Unforced.FracCell.ModeStripIntegrable
public import NavierStokes.Unforced.FracCell.StrainFaceHeightTurn
public import NavierStokes.Unforced.FracCell.CellFormBoundSharp
public import NavierStokes.Unforced.FracCell.StrainFaceSideStripIntegrable
public import NavierStokes.Unforced.FracCell.HeightModeIbp
public import NavierStokes.Unforced.FracCell.CircleWeak
public import NavierStokes.Unforced.FracCell.ModeHeightParts
public import NavierStokes.Unforced.FracCell.HeightModeWeak
public import NavierStokes.Unforced.FracCell.ModeRadialWeakProof
public import NavierStokes.Unforced.FracCell.RadialTrace
public import NavierStokes.Unforced.FracCell.CylinderComp
public import NavierStokes.Unforced.FracCell.ModeRadialPartsA
public import NavierStokes.Unforced.FracCell.ModeRadialPartsF
public import NavierStokes.Unforced.FracCell.RadialAxisCross
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTangent
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTurn
public import NavierStokes.Unforced.FracCell.StrainFaceHeightNormal
public import NavierStokes.Unforced.FracCell.CylinderFlux
public import NavierStokes.Unforced.FracCell.CellDensityModes
public import NavierStokes.Unforced.FracCell.MeshFarCoef
public import NavierStokes.Unforced.FracCell.StripTrace
public import NavierStokes.Unforced.FracCell.RadialMixedWeak
public import NavierStokes.Unforced.FracCell.FieldModeSquare
public import NavierStokes.Unforced.FracCell.RowCouplingSquare
public import NavierStokes.Unforced.FracCell.ModeTurn
public import NavierStokes.Unforced.FracCell.BasisEnergySum
public import NavierStokes.Unforced.FracCell.ProjCoef
public import NavierStokes.Unforced.FracCell.CornerIndependence
public import NavierStokes.Unforced.FracCell.SharpYCharge
public import NavierStokes.Unforced.FracCell.SharpYModeExpansion
public import NavierStokes.Unforced.FracCell.SharpYDensityRegular
public import NavierStokes.Unforced.FracCell.SharpYSharpField
public import NavierStokes.Unforced.FracCell.SharpYChargeRegular
public import NavierStokes.Unforced.FracCell.SharpCircleBound
public import NavierStokes.Unforced.FracCell.SharpSupremumRegular
public import NavierStokes.Unforced.FracCell.SharpYSharpEnergyTail
public import NavierStokes.Unforced.FracCell.ResolvedEnergy
public import NavierStokes.Unforced.FracCell.UnresolvedEnergy
public import NavierStokes.Unforced.FracCell.UnresolvedRowPoint
public import NavierStokes.Unforced.FracCell.ClassRowSq
public import NavierStokes.Unforced.FracCell.UnresolvedPairIntegrable
public import NavierStokes.Unforced.FracCell.UnresolvedChargeFinite
public import NavierStokes.Unforced.FracCell.UnresolvedRowClass
public import NavierStokes.Unforced.FracCell.GaugeInvariance
public import NavierStokes.Unforced.FracCell.SharpCrossYStrainSquare
public import NavierStokes.Unforced.FracCell.SharpCrossYTargetSquare
public import NavierStokes.Unforced.FracCell.SharpCrossYUnfolded
public import NavierStokes.Unforced.FracCell.EnergyCrossIntegrable
public import NavierStokes.Unforced.FracCell.SharpEnergyTailRegular
public import NavierStokes.Unforced.FracCell.CircleSliceRegular
public import NavierStokes.Unforced.FracCell.CircleSliceCoupling
public import NavierStokes.Unforced.FracCell.DensitySlice
public import NavierStokes.Unforced.FracCell.EnergyPairIntegrable
public import NavierStokes.Unforced.FracCell.MeshDataAffine
public import NavierStokes.Unforced.FracCell.SharpCircleMean
public import NavierStokes.Unforced.FracCell.MeshSkeleton
public import NavierStokes.Unforced.FracCell.MeshGaugeLinear
public import NavierStokes.Unforced.FracCell.SharpDensityModeSeries
public import NavierStokes.Unforced.FracCell.SharpEnergyModeSum
public import NavierStokes.Unforced.FracCell.SharpYClassCrossSt
public import NavierStokes.Unforced.FracCell.SharpCircleStrain
public import NavierStokes.Unforced.FracCell.SharpWaveSumBound
public import NavierStokes.Unforced.FracCell.SharpEnergyStrainIdentity
public import NavierStokes.Unforced.FracCell.SharpEnergyVelocityCoef
public import NavierStokes.Unforced.FracCell.ClassCrossRegular
public import NavierStokes.Unforced.FracCell.SharpEnergyVorticityIdentity
public import NavierStokes.Unforced.FracCell.SharpCircleWave
public import NavierStokes.Unforced.FracCell.SegmentIndependence
public import NavierStokes.Unforced.FracCell.MeshStreamInd

/-!
# The bound for one cell, closed from its parts

## Motivation

The split of the quadratic form of a fractional cell certificate asks, for each cell of the
mesh, that a finite quadratic form of the moments of a perturbation is at most the part of the
true form on the cell (`cell_bound` of `IsCellSplit`). This is where an estimate for every
perturbation is reduced to a matrix. The proof is spread over many modules, each of which
proves one proposition from other propositions. This module composes them, until the bound
for one cell has no proposition left as a hypothesis. It serves the analogue with fractional
dissipation (question `unforced`).

## The idea

The bound is the composition of two inequalities, for an admissible tuple `x` and pin
multipliers `ζ`. First, `4π · cellForm ≤ cellPart` (`CellFormBoundStatement`): the cell form,
which is written in the angular modes of the field on the rectangle of the cell, is a lower
bound of the part of the true form on the cell. Its proof expands the density in modes, uses
the energy inequalities for the resolved and the unresolved modes, and a sharp bound for the
part of the field that the cell does not resolve. Second,
`quadValue (cellMatrix) (state) ≤ 4π · cellForm`: the matrix of the cell is below the cell
form. This goes through the coordinates of the cell (`IsCellCoords`): the matrix is embedded in
a given matrix in skeleton coordinates, the given matrix is below the exact formula, and the
exact formula at the coordinates of `x` is at most `cellForm / splitVisc`
(`ExactFormulaBoundStatement`), for the canonical inputs. Each theorem of the module has the
form `X_of_Y`: it proves a proposition `X` from fewer hypotheses than the theorem before, by
inserting the proof of one of them from an imported module.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.cellBound_closed`: let `1 < α < 5/4` and let
  `IsFormData α c` hold. Let `Sp` be a cell split whose moment map has the value `κ_i` in the
  slot `kappaSlot i` for admissible tuples, and whose free map vanishes on these slots. Let
  `K₂` be a cell of the split that agrees almost everywhere with the solid of a cell box `K`,
  with `IsCellData α c K S B Cl R`, `IsCellCoords α c Sp K₂ K S B Cl R C`, and such that the rows
  of the cell are exactly `R.rowSet`. Then for every admissible `x` and every `ζ`,
  `quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ`.
* **all** `Breakdown.CellCert.CellAnalysis.cellBound_of_cellData_of`: the same conclusion from
  `CellFormBoundStatement` and the hypothesis
  `quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ 4π · cellForm c K S R α B Cl x ζ`.
* **all** `Breakdown.CellCert.CellCoordinates.cellMatrix_le_cellForm_of_open`: that hypothesis,
  from `IsCellCoords` and the statements `CanonicalInputsValidStatement`,
  `SegmentIndependenceStatement` and `CornerIndependenceStatement`.
* **all** `Breakdown.CellCert.CellFormula.exactFormulaBound_holds`: `ExactFormulaBoundStatement`
  holds: for valid formula inputs, the exact formula at the coordinates of an admissible tuple
  is at most `cellForm / splitVisc`.
* **all** `Breakdown.CellCert.CellFormula.strainFace_holds`: `StrainFaceStatement` holds: the
  strain values on the faces of a cell layout are linear in the true data of an admissible
  tuple.
* **all** `Breakdown.CellCert.CellFormula.modeIntegrable_holds`: `ModeIntegrableStatement`
  holds: for a field of second order the velocity modes and the gradient modes, times the
  line weight, are integrable on the rectangle of every cell box.
* **all** `Breakdown.CellCert.CellCoordinates.fluxStream_holds`,
  `Breakdown.CellCert.CellFormula.cylinderFlux_holds`,
  `Breakdown.CellCert.CellFormula.gaugeShiftOf_holds`,
  `Breakdown.CellCert.CellAnalysis.densitySlice_holds`,
  `Breakdown.CellCert.CellAnalysis.unresolvedRowClass_holds`,
  `Breakdown.CellCert.CellAnalysis.rowModeUnfolded_holds`: the propositions
  `FluxStreamStatement`, `CylinderFluxStatement`, `GaugeShiftOfStatement`,
  `DensitySliceStatement`, `UnresolvedRowClassStatement` and `RowModeUnfoldedStatement`, without
  hypotheses.

The module has 52 public declarations. The others are intermediate compositions, which state
one of the propositions above, or the bound itself, from a list of propositions; they are not
listed.

## Relations

The module imports more than a hundred modules of `FracCell`; each gives the proof of one
proposition.
The propositions are stated in `NavierStokes.Unforced.FracCell.StCellBound`,
`NavierStokes.Unforced.FracCell.StCoordsProof`, `NavierStokes.Unforced.FracCell.StEnergyProof`,
`NavierStokes.Unforced.FracCell.FormulaDefs` and
`NavierStokes.Unforced.FracCell.FormulaDataDefs`, among others. The last step inserts
`Breakdown.CellCert.CellFormula.layoutRowValue_holds`.
`NavierStokes.Unforced.FracCell.FinalChain` uses
`Breakdown.CellCert.CellCoordinates.cellBound_closed`.

## What stays open

The bound is for one cell whose data satisfy `IsCellData` and `IsCellCoords`. These are
hypotheses: conditions on the scalars, bases, classes, rows and coordinates of the cell, which a
fractional cell system has to supply.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem cellBound_of_cellData_of (hF : CellFormBoundStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N)
    (hc : IsFormData α c) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (Sp : CellSplit k N) (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R)
    (K₂ : Fin Sp.cellCount) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet)
    (hW4 : ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      Finite.quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤
        4 * Real.pi * CellScalars.cellForm c K S R α B Cl x ζ) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      Finite.quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  fun x hx ζ => le_trans (hW4 x hx ζ)
    (hF α hα₁ hα₂ c hc K S B Cl Sp R hd hd.weight_axisymmetric K₂ hcell hrows x hx ζ)

theorem cellSharpBound_of_leaves (hT : SharpCoefTailStatement) (hB : SharpBoundStatement) :
    CellSharpBoundStatement :=
  cellSharpBound_of sharpTargetSquare (sharpCore_of_leaves sharpTargetSquare hT hB)

theorem cellSharpBound_of_open (hS : ModeSquareIntegrableStatement) (hRP : ModeRadialPartsStatement)
    (hHP : ModeHeightPartsStatement) (hW : ModeRadialWeakStatement) (hIbp : CellFormula.HeightModeIbpStatement)
    (hI : SharpRowIdentityStatement) (hC : UnresolvedRowClassStatement) (hY : SharpYChargeStatement) :
    CellSharpBoundStatement :=
  cellSharpBound_of_leaves (sharpCoefTail_of hS hRP hHP hW hIbp) (sharpBound_of hI hC hY)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

theorem localFormBound_of_open (hR : ComponentRadialStatement) (hH : ComponentHeightStatement)
    (hA : ComponentAngularStatement) (hT : TopFormStatement) (hC : ClassFormStatement)
    (hI : PairIntegrableStatement) (hX : CrossFormStatement) : LocalFormBoundStatement :=
  localFormBound_of (energyForm_of hR hH hA hT) hC
    (pairForm_holds_of_parts hI lowStrainExpansion lowVelocityExpansion) hX

end Breakdown.CellCert.CellEnergy

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

theorem exactFormulaBound_of_leaves (hQ : FormulaQuadraticStatement) (hN : NearIdentityStatement)
    (hS : SynthesisStatement) (hY : YCoefLinearStatement) : ExactFormulaBoundStatement := by
  intro α hα₁ hα₂ k N slots c hc K S B Cl R hd hfar hv F hF x hx ζ
  exact exactFormula_represents_of polarization hQ hN (rowYIdentity_of hS hY) farIdentity α hα₁ hα₂ c hc K S B
    Cl R hd hfar hv F hF x hx ζ

theorem shiftedRealReduction_of_leaves (hS : SegmentIndependenceStatement) (hC : CornerIndependenceStatement) :
    ShiftedRealReductionStatement :=
  shiftedRealReduction_of conjugateData_holds (planeDeleted_of hS hC)

theorem relationsHold_of_leaves (h1 : RelRadialCoefStatement) (h2 : RelHeightCoefStatement)
    (h3 : RelTurnStatement) (h6 : ModeRadialWeakStatement) (h7 : RelHeightSideStatement)
    (h8 : AxisModeIntegrableStatement) (h9 : AxisFluxStatement) (h10 : RelStreamStatement)
    (h11 : RelSideSplitStatement) : RelationsHoldStatement :=
  relationsHold_of h1 h2 h3 relTrace_holds relZeroMode_holds (relRadialSide_of h6) h7 (relAxis_of h8 h9) h10 h11

theorem shiftedParam_of (h1 : TrueParamStatement) : ShiftedParamStatement :=
  shiftedParam_of_recover h1 paramRecover

theorem shiftedParam_of_relations (h : RelationsHoldStatement) : ShiftedParamStatement :=
  shiftedParam_of (trueParam_of h paramRecover)

theorem exactFormulaBound_of_coefLinear (hY : YCoefLinearStatement) : ExactFormulaBoundStatement :=
  exactFormulaBound_of_leaves formulaQuadratic (nearIdentity_of synthesis hY) synthesis hY

theorem exactFormulaBound_holds : ExactFormulaBoundStatement :=
  exactFormulaBound_of_coefLinear yCoefLinear

theorem gaugeShiftOf_holds : GaugeShiftOfStatement :=
  gaugeShiftOf_of conjugateData_holds

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem cellMatrix_le_cellForm_of_open (h2 : CanonicalInputsValidStatement) (hSeg : SegmentIndependenceStatement)
    (hCor : CornerIndependenceStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) {k N : ℕ} (c : FracCellData k N)
    (hc : IsFormData α c) (Sp : CellSplit k N) (hS : ∀ x, IsAdmissible c x → ∀ i,
      Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i) (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ 4 * Real.pi * CellScalars.cellForm c K S R α B Cl x ζ :=
  cellMatrix_le_cellForm_of_parts exactFormulaBound_holds h2 (shiftedRealReduction_of_leaves hSeg hCor) gaugeShiftOf_holds α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd C hC
    hC.param_conj_closed

theorem cellBound_of_open (hF : CellFormBoundStatement) (h2 : CanonicalInputsValidStatement)
    (hSeg : SegmentIndependenceStatement) (hCor : CornerIndependenceStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_cellData_of hF α hα₁ hα₂ c hc K S B Cl Sp R hd K₂ hcell hrows
    (cellMatrix_le_cellForm_of_open h2 hSeg hCor α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd C hC)

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

theorem fluxStream_of_open (hC : CylinderFluxStatement) (hA : RadialAxisCrossStatement)
    (hI : StreamIndependenceStatement) (hH : FluxHeightStatement) : FluxStreamStatement :=
  fluxStream_of (fluxRadial_of hC hA hI) hH (streamPlane_of hI)

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem modeIntegrable_holds : ModeIntegrableStatement := by
  intro m v G H hs K hK n a
  exact ⟨CellAnalysis.LowEntry.Internal.modeVec_int K hK m n hs.velocity_six a,
    fun b => CellAnalysis.LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two a b⟩

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

theorem localFormBound_of_modes (hT : RadialTraceStatement) (hW : HeightModeWeakStatement)
    (hC : CircleWeakStatement) (hI : PairIntegrableStatement) (hX : CrossFormStatement) : LocalFormBoundStatement :=
  localFormBound_of_open (componentRadial hT) (componentHeight hW)
    (componentAngular_of (angularFrame_of_circle hC) modeIntegrable_holds) (topForm_holds modeIntegrable_holds)
    classForm_holds hI hX

end Breakdown.CellCert.CellEnergy

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

theorem relationsHold_of_modes (hRP : CellFormula.ModeRadialPartsStatement) (hIbp : HeightModeIbpStatement)
    (hA : AngularModeStatement) (hW : ModeRadialWeakStatement) (hAI : AxisModeIntegrableStatement)
    (hAF : AxisFluxStatement) (hS : ModeStripIntegrableStatement) (hF : CylinderFluxStatement)
    (hR : ModeRectIntegrableStatement) : RelationsHoldStatement :=
  relationsHold_of_leaves (relRadialCoef_of hRP) (relHeightCoef_of hIbp) (relTurn_of modeIntegrable_holds hA) hW
    (relHeightSide_of hIbp modeIntegrable_holds) hAI hAF (relStream_of hS hF) (relSideSplit_of_integrable hR)

theorem canonicalInputsValid_of_open (hL : LayoutRowValueStatement) (hG : GaugeInvarianceStatement)
    (hLF : CellEnergy.LocalFormBoundStatement) (hSP : ShiftedParamStatement) (hSeg : SegmentIndependenceStatement)
    (hCor : CornerIndependenceStatement) (hSF : StrainFaceStatement) : CanonicalInputsValidStatement :=
  canonicalInputsValid_of hL hG hLF lowEntry_holds hSP (shiftedRealReduction_of_leaves hSeg hCor) hSF

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem cellBound_of_parts (hF : CellFormBoundStatement) (hL : LayoutRowValueStatement)
    (hG : GaugeInvarianceStatement) (hLF : CellEnergy.LocalFormBoundStatement) (hSP : ShiftedParamStatement)
    (hSF : StrainFaceStatement) (hSeg : SegmentIndependenceStatement) (hCor : CornerIndependenceStatement)
    (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_open hF (canonicalInputsValid_of_open hL hG hLF hSP hSeg hCor hSF) hSeg hCor α hα₁ hα₂ c hc Sp hS
    hfree K₂ K S B Cl R hd C hC hcell hrows

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

theorem relationsHold_of_core (hRP : CellFormula.ModeRadialPartsStatement) (hIbp : HeightModeIbpStatement)
    (hC : CellEnergy.CircleWeakStatement) (hW : ModeRadialWeakStatement) (hF : CylinderFluxStatement) :
    RelationsHoldStatement :=
  relationsHold_of_modes hRP hIbp (angularMode hC) hW axisModeIntegrable
    (axisFlux_of axisModeIntegrable hRP (angularMode hC)) modeStripIntegrable hF modeRectIntegrable

theorem shiftedParam_of_core (hRP : CellFormula.ModeRadialPartsStatement) (hIbp : HeightModeIbpStatement)
    (hC : CellEnergy.CircleWeakStatement) (hW : ModeRadialWeakStatement) (hF : CylinderFluxStatement) :
    ShiftedParamStatement :=
  shiftedParam_of_relations (relationsHold_of_core hRP hIbp hC hW hF)

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem cellSharpBound_of_modes (hRP : ModeRadialPartsStatement) (hHP : ModeHeightPartsStatement)
    (hW : ModeRadialWeakStatement) (hIbp : CellFormula.HeightModeIbpStatement) (hI : SharpRowIdentityStatement)
    (hC : UnresolvedRowClassStatement) (hY : SharpYChargeStatement) : CellSharpBoundStatement :=
  cellSharpBound_of_open modeSquareIntegrable hRP hHP hW hIbp hI hC hY

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem farMajorant_of_coef (hcoef : FarCoefStatement) : FarMajorantStatement :=
  farMajorant_of tailMajorant_holds hcoef cylinderComp

theorem cellSharpBound_of_remaining (hI : SharpRowIdentityStatement) (hC : UnresolvedRowClassStatement)
    (hY : SharpYChargeStatement) : CellSharpBoundStatement :=
  cellSharpBound_of_modes modeRadialParts modeHeightParts modeRadialWeak CellFormula.heightModeIbp_holds hI hC hY

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem cylinderFlux_of_trace (hT : StripTraceStatement) : CylinderFluxStatement :=
  cylinderFlux_of modeStripIntegrable (angularMode CellEnergy.circleWeak) hT

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem sharpRowIdentity_of_unfolded (hU : RowModeUnfoldedStatement) : SharpRowIdentityStatement :=
  sharpRowIdentity_of_parts (modeSquare_of fieldModeSquare_holds rowCouplingSquare_holds) hU modeTurn_holds
    basisEnergySum_holds projCoef_holds

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem cylinderFlux_holds : CylinderFluxStatement :=
  cylinderFlux_of_trace stripTrace_holds

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem fluxStream_of_segment (hI : StreamIndependenceStatement) (hH : FluxHeightStatement) :
    FluxStreamStatement :=
  fluxStream_of_open cylinderFlux_holds radialAxisCross hI hH

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem sharpEnergyTail_of_open (hP : ModeEnergySumStatement) (hSI : ModeStrainIdentityStatement)
    (hVI : ModeVorticityIdentityStatement) (hVC : ModeVelocityCoefStatement)
    (hR : EnergyTailRegularStatement) : SharpEnergyTailStatement :=
  sharpEnergyTail_of_parts hP
    (modeStrainCoef_of (resolvedEnergy_of_modeFacts modeSquareIntegrable modeRadialParts modeHeightParts)
      unresolvedEnergy hSI)
    (modeVorticityCoef_of (resolvedEnergy_of_modeFacts modeSquareIntegrable modeRadialParts modeHeightParts) hVI)
    hVC hR

theorem sharpSupremum_of_open (hS : SharpCircleStrainStatement) (hM : SharpCircleMeanStatement)
    (hW : SharpCircleWaveStatement) (hB : WaveSumBoundStatement) : SharpSupremumStatement :=
  sharpSupremum_of sharpCircleSquare_holds (sharpCircleBound_of hS (sharpCircleCoupling_of hM hW))
    (sharpSupremumRegular_of hB)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem densitySlice_holds : DensitySliceStatement :=
  densitySlice_of circleSliceRegular_holds circleSliceCoupling_holds

theorem unresolvedRowClass_holds : UnresolvedRowClassStatement :=
  unresolvedRowClass_of unresolvedRowPoint_holds unresolvedPairIntegrable_holds classRowSq_holds
    unresolvedChargeFinite_holds

theorem sharpEnergyTail_of_rest (hSI : ModeStrainIdentityStatement) (hVI : ModeVorticityIdentityStatement)
    (hVC : ModeVelocityCoefStatement) : SharpEnergyTailStatement :=
  sharpEnergyTail_of_open modeEnergySum_holds hSI hVI hVC (energyTailRegular_of_series modeSeries_holds)

theorem sharpSupremum_of_rest (hS : SharpCircleStrainStatement) (hW : SharpCircleWaveStatement)
    (hB : WaveSumBoundStatement) : SharpSupremumStatement :=
  sharpSupremum_of_open hS sharpCircleMean_holds hW hB

theorem sharpCrossSymm_of_rest (hX : WaveCrossRegularStatement) : SharpCrossSymmStatement :=
  sharpCross_of_leaves basisEnergySum_holds projCoef_holds fieldModeSquare_holds yTargetSquare_holds
    yStrainSquare_holds modeTurn_holds
    (sharpEnergy_of (sharpCoefTail_of modeSquareIntegrable modeRadialParts modeHeightParts modeRadialWeak
      CellFormula.heightModeIbp_holds))
    (yUnfolded_of_leaves fieldModeSquare_holds projCoef_holds yStrainSquare_holds
      (densityRegular_of_series modeSeries_holds) hX)

theorem sharpYCharge_of_rest (hX : ModeExpansionRegularStatement) (hS : SharpCircleStrainStatement)
    (hW : SharpCircleWaveStatement) (hB : WaveSumBoundStatement) (hC : SharpCrossStatement)
    (hK : ClassCrossStatement) (hSI : ModeStrainIdentityStatement) (hVI : ModeVorticityIdentityStatement)
    (hVC : ModeVelocityCoefStatement) : SharpYChargeStatement :=
  sharpYCharge_of_leaves (modeExpansion hX) (densityRegular_of_series modeSeries_holds) sharpField
    (sharpSupremum_of_rest hS hW hB) hC hK chargeRegular (sharpEnergyTail_of_rest hSI hVI hVC)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem waveCrossRegular_of_expansion (h : ModeExpansionRegularStatement) : WaveCrossRegularStatement := by
  intro α ha1 ha2 k N c hc K S B Cl slots R hd hw x hx n hn m _
  obtain ⟨_, _, _, _, _, _, _, _, _, hW, _⟩ := h α ha1 ha2 c hc K S B Cl R hd hw x hx
  exact hW n hn m

theorem sharpCrossSymm_of_expansion (hX : ModeExpansionRegularStatement) : SharpCrossSymmStatement :=
  sharpCrossSymm_of_rest (waveCrossRegular_of_expansion hX)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem fluxStream_holds : FluxStreamStatement :=
  fluxStream_of_segment streamIndependence_holds fluxHeight

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem modeExpansionRegular_of_series (hT : ThirdSeriesStatement) (hG : GradSeriesStatement)
    (hW : ModeWaveRegularStatement) : ModeExpansionRegularStatement :=
  modeExpansionRegular_of modeSeries_holds hT hG hW

theorem sharpCrossSymm_of_series (hT : ThirdSeriesStatement) (hG : GradSeriesStatement)
    (hW : ModeWaveRegularStatement) : SharpCrossSymmStatement :=
  sharpCrossSymm_of_expansion (modeExpansionRegular_of_series hT hG hW)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem sharpCross_of_symm (h : SharpCrossSymmStatement) : SharpCrossStatement :=
  fun α h1 h2 _ _ c hc K S B Cl _ R hd hw x hx ζ => h α h1 h2 c hc hd.model_strain_symm K S B Cl R hd hw x hx ζ

theorem sharpCross_of_series (hT : ThirdSeriesStatement) (hG : GradSeriesStatement)
    (hW : ModeWaveRegularStatement) : SharpCrossStatement :=
  sharpCross_of_symm (sharpCrossSymm_of_series hT hG hW)

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem sharpYCharge_of_cross (hT : ThirdSeriesStatement) (hG : GradSeriesStatement)
    (hW : ModeWaveRegularStatement) (hK : ClassCrossStatement) : SharpYChargeStatement :=
  sharpYCharge_of_rest (modeExpansionRegular_of_series hT hG hW) sharpCircleStrain_holds sharpCircleWave_holds
    waveSumBound_holds (sharpCross_of_series hT hG hW) hK modeStrainIdentity_holds modeVorticityIdentity_holds
    modeVelocityCoef_holds

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem rowModeUnfolded_holds : RowModeUnfoldedStatement :=
  rowModeUnfolded_of_circle fieldModeSquare_holds rowCouplingSquare_holds projCoef_holds rowCircleSeries_holds

theorem sharpYCharge_of_wave (hW : ModeWaveRegularStatement) (hK : ClassCrossStatement) : SharpYChargeStatement :=
  sharpYCharge_of_cross thirdSeries_holds gradSeries_holds hW hK

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem strainFace_holds : StrainFaceStatement :=
  strainFace_of_axis axisGradModeIntegrable_holds

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem cellBound_of_wave (hW : ModeWaveRegularStatement) (hK : ClassCrossStatement) (hL : LayoutRowValueStatement)
    (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_parts (cellFormBound_of_sharp (cellDensityModes_of densitySlice_holds)
      (cellSharpBound_of_remaining (sharpRowIdentity_of_unfolded rowModeUnfolded_holds) unresolvedRowClass_holds
        (sharpYCharge_of_wave hW hK))) hL gaugeInvariance_holds
    (CellEnergy.localFormBound_of_modes CellEnergy.radialTrace CellEnergy.heightModeWeak CellEnergy.circleWeak
      CellEnergy.pairIntegrable_holds CellEnergy.crossForm_closed)
    (shiftedParam_of_core CellFormula.modeRadialParts heightModeIbp_holds CellEnergy.circleWeak
      CellAnalysis.modeRadialWeak cylinderFlux_holds)
    strainFace_holds segmentIndependence_holds cornerIndependence_holds α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd
    C hC hcell hrows

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

theorem cellBound_of_waveRegular (hW : ModeWaveRegularStatement) (hL : LayoutRowValueStatement)
    (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_wave hW classCross_closed hL α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd C hC hcell hrows

theorem cellBound_of_layoutRow (hL : LayoutRowValueStatement)
    (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_waveRegular modeWaveRegular_holds hL α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd C hC hcell hrows

theorem cellBound_closed
    (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (hc : IsFormData α c) (Sp : CellSplit k N)
    (hS : ∀ x, IsAdmissible c x → ∀ i, Sp.moment x (Sp.kappaSlot i) = x.2.2.2.1 i)
    (hfree : ∀ i j, Sp.freeMap (Sp.kappaSlot i) j = 0)
    (K₂ : Fin Sp.cellCount) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N Sp.slots k) (hd : IsCellData α c K S B Cl R) (C : CellCoords k Sp.slots)
    (hC : IsCellCoords α c Sp K₂ K S B Cl R C) (hcell : Sp.cell K₂ =ᵐ[volume] K.solid)
    (hrows : ∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) :
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      quadValue (Sp.cellMatrix K₂) (Sp.stateOf x ζ) ≤ Sp.cellPart c α K₂ x ζ :=
  cellBound_of_layoutRow CellFormula.layoutRowValue_holds α hα₁ hα₂ c hc Sp hS hfree K₂ K S B Cl R hd C hC hcell hrows

end Breakdown.CellCert.CellCoordinates
