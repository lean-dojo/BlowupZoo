/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.CertCell.CellLayerStatements
public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyPotentialParts
public import NavierStokes.Unforced.CertCell.AssemblyRowParts
public import NavierStokes.Unforced.CertCell.CreditEvalStatements
public import NavierStokes.Unforced.CertCell.AssemblyExteriorValueSets
public import NavierStokes.Unforced.CertCell.ShapeLogPhase
public import NavierStokes.Unforced.CertCell.ShapeOriginProfile
public import NavierStokes.Unforced.CertCell.ShapeSplineSmooth
public import NavierStokes.Unforced.CertCell.ShapeSplineSlope
public import NavierStokes.Unforced.CertCell.ShapeSplineDeriv
public import NavierStokes.Unforced.CertCell.ShapeSplineReflect
public import NavierStokes.Unforced.CertCell.ShapeSplineConj
public import NavierStokes.Unforced.CertCell.ShapeSplineAgree
public import NavierStokes.Unforced.CertCell.ShapeJetJoin
public import NavierStokes.Unforced.CertCell.ShapeJetReflect
public import NavierStokes.Unforced.CertCell.ShapeJetConjReflect
public import NavierStokes.Unforced.CertCell.ShapeJetStart
public import NavierStokes.Unforced.CertCell.ShapeJetVanish
public import NavierStokes.Unforced.CertCell.ShapeJetValid
public import NavierStokes.Unforced.CertCell.ShapeClosureData
public import NavierStokes.Unforced.CertCell.ShapeAngularFactor
public import NavierStokes.Unforced.CertCell.ShapeTypeOneOff
public import NavierStokes.Unforced.CertCell.ShapeTypeOneOrigin
public import NavierStokes.Unforced.CertCell.ShapeTypeOneSmooth
public import NavierStokes.Unforced.CertCell.ShapeTypeOneDecay
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoOff
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoSmooth
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecay
public import NavierStokes.Unforced.CertCell.ShapeSphericalDiv
public import NavierStokes.Unforced.CertCell.ShapeKeyDivergence
public import NavierStokes.Unforced.CertCell.ShapeKeyTime
public import NavierStokes.Unforced.CertCell.ShapeKeyRotation
public import NavierStokes.Unforced.CertCell.ShapeKeyFlip
public import NavierStokes.Unforced.CertCell.ShapeKeyConj
public import NavierStokes.Unforced.CertCell.ShapeFieldSmooth
public import NavierStokes.Unforced.CertCell.ShapeFieldDiv
public import NavierStokes.Unforced.CertCell.ShapeFieldWeak
public import NavierStokes.Unforced.CertCell.ShapeFieldDecay
public import NavierStokes.Unforced.CertCell.ShapeFieldClassClosed
public import NavierStokes.Unforced.CertCell.ShapeFieldSecondDerivFlip
public import NavierStokes.Unforced.CertCell.ShapeFieldModes
public import NavierStokes.Unforced.CertCell.ShapeFieldExpandGrad
public import NavierStokes.Unforced.CertCell.ShapeFieldExpansion
public import NavierStokes.Unforced.CertCell.ShapeCompactSupport
public import NavierStokes.Unforced.CertCell.ShapeActuator
public import NavierStokes.Unforced.CertCell.ShapeMeasurable
public import NavierStokes.Unforced.CertCell.ShapeSecondSymmetric
public import NavierStokes.Unforced.CertCell.ShapeSecondSymmetricProof
public import NavierStokes.Unforced.CertCell.ScalarPlaneMin
public import NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks
public import NavierStokes.Unforced.CertCell.ClassSupportLinks
public import NavierStokes.Unforced.CertCell.ModeOffLattice
public import NavierStokes.Unforced.CertCell.HalfPlaneReduction
public import NavierStokes.Unforced.CertCell.RotationAverage
public import NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor
public import NavierStokes.Unforced.CertCell.ModeFlip
public import NavierStokes.Unforced.CertCell.LabelArithmetic
public import NavierStokes.Unforced.CertCell.ModeTermFlip
public import NavierStokes.Unforced.CertCell.StretchFlip
public import NavierStokes.Unforced.CertCell.VelocitySixthIntegral
public import NavierStokes.Unforced.CertCell.SixthPower
public import NavierStokes.Unforced.CertCell.PlaneDataFlipLinks
public import NavierStokes.Unforced.CertCell.TraceFlip
public import NavierStokes.Unforced.CertCell.TraceMatch
public import NavierStokes.Unforced.CertCell.ModeHeightDerivative
public import NavierStokes.Unforced.CertCell.StripMomentTrace
public import NavierStokes.Unforced.CertCell.TraceHeight
public import NavierStokes.Unforced.CertCell.StripDataFlipLinks
public import NavierStokes.Unforced.CertCell.CornerDataFlipLinks
public import NavierStokes.Unforced.CertCell.ScalarPlaneFlip
public import NavierStokes.Unforced.CertCell.ScalarHeightDerivative
public import NavierStokes.Unforced.CertCell.CornerFlip
public import NavierStokes.Unforced.CertCell.CornerMatch
public import NavierStokes.Unforced.CertCell.CornerTrace

/-!
# From the parts of the cell layer to the junction facts and to the coercive clause

The top theorem of the cell layer needs five junction facts for the given data; we derive them from
the propositions of the layer and the conditions on the entries. If `CellLayerParts` holds,
`Breakdown.CertCell.cellJunctions_of_parts` gives `CellJunctions D R e T` for data with
`CellHypothesis D X R T e`, `GivenShape.ShapeValuesFacts D` and
`CellLayerEntryConditions D R T e Y`. `Breakdown.CertCell.extendedCoerciveClause_of_parts` composes
this with the top theorem and concludes `CoerciveWeak.ExtendedCoerciveClause D.cert`.
`Breakdown.CertCell.extendedCoerciveClause_closed` applies it to
`Breakdown.CertCell.cellLayerParts_closed`.

## Motivation

The top theorem of the cell layer needs, besides the cell hypothesis, five junction facts for
the given data: the unresolved modes cost nothing, the exterior of the mesh is nonnegative,
a pressure is recovered, each cell has its residual bound, and the tree state is reached from
the initial state. This module derives the five facts from the propositions of the layer and
the conditions on the entries, and it composes the result with the top theorem. It serves
the chain from a cell system to an extended certificate (question `unforced`).

## The idea

The first half closes two families of propositions: the shape statements (a field given by
splines and jets in charts is smooth, decays, is divergence free and has a finite expansion in
harmonics) and the bridge statements (modes, traces, the reduction to the half plane). The
second half is `cellJunctions_of_parts`. From the cell hypothesis it reads off the facts that
the assembly needs: the second derivative of the given field is symmetric, the weights are
admissible, the bounds are measurable, the lower bounds of the coefficients hold, the
negative form is finite. These give `FieldRegular`, `AssemblyRegular` and `AssemblyConditions`
for the entries `Y`. Then each of the five junction facts is one application of a part of
`CellLayerParts`. The last two theorems apply the top theorems of
`NavierStokes.Unforced.CertCell.TopStatements` to these junction facts.

## Main results

* **all** `Breakdown.CertCell.cellJunctions_of_parts`: if `CellLayerParts` holds, then for all
  data with `CellHypothesis D X R T e`, `GivenShape.ShapeValuesFacts D` and
  `CellLayerEntryConditions D R T e Y`, the structure `CellJunctions D R e T` holds.
* **all** `Breakdown.CertCell.extendedCoerciveClause_of_parts`: if `CellLayerParts` holds, then
  under the same hypotheses on the data and six further ones (nonnegative radii of the adjoint
  set, `weightFn ≤ weightMax`, the bound of the actuators, admissible weights for the model, and
  the two inequalities for `coerciveL2` and `coercivePin`),
  `CoerciveWeak.ExtendedCoerciveClause D.cert` holds.
* **all** `Breakdown.CertCell.GivenShape.shapeParts_closed`,
  `Breakdown.CertCell.GivenShape.jetParts_closed`: the structures `ShapeParts` (33 propositions on
  splines, jets, keys and shape fields) and `JetParts` hold.
* **all** `Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed`,
  `Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed`: the two kinds of key fields are smooth.
* **all** `Breakdown.CertCell.modeDensityBridge_closed`: the proposition
  `Bridge.ModeDensityBridgeHolds`: the integrals of the densities over a period and `ℝ³` are
  `4π` times the half plane forms.
* **all** `Breakdown.CertCell.velocitySixthIntegral_closed`,
  `Breakdown.CertCell.modeHeightDeriv_closed`, `Breakdown.CertCell.planeDataFlip_closed`: the
  time integral of the `L⁶` norm of a perturbation is finite; the modes have weak derivatives
  in `z`; the traces on `z = 0` of reflected modes are the traces up to a sign.

There are 9 further theorems. Eight of them close one proposition each: on the slope of
joined splines, the divergence of key fields, the harmonic expansion and the symmetric second
derivative of a shape field, and the flips of strip, corner and scalar data.

## Relations

The module imports 79 modules: the `Shape` modules, the `Mode`, `Trace` and `Corner` modules of
the bridge, and `NavierStokes.Unforced.CertCell.TopStatements`, whose theorems
`Breakdown.CertCell.extendedCoerciveClause_of_cellLayer` and
`Breakdown.CertCell.rowRestClause_of_cellHypothesis` it applies.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses `cellJunctions_of_parts` and
`extendedCoerciveClause_of_parts`; modules of `CellReduction` use `shapeParts_closed` and
`jetParts_closed`.

## What stays open

`CellLayerParts` is a hypothesis of the two main theorems;
`NavierStokes.Unforced.CertCell.CellLayerClosed` proves it. The cell hypothesis, the shape
facts and the entry conditions are conditions on the data of a cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

theorem joinedSplineGradSlopeBound_closed : JoinedSplineGradSlopeBound :=
  joinedSplineGradSlopeBound_of_smooth joinedSplineSmooth

/-- The key fields with `κ.label.1 ≠ 0` are `C¹` with a gradient that is Lipschitz on every ball.
This is `TypeOneKeySmooth`: for shape parameters `P`, time field data `D` and a key `κ` of `D`,
`keyVector P κ (D.amp κ) σ` satisfies `IsKeyFieldSmooth`. The proof is
`typeOneKeySmooth_of_off_origin` applied to the regularity away from the origin
(`typeOneKey_off_of`) and at the origin (`typeOneKey_origin`). -/
theorem typeOneKeySmooth_closed : TypeOneKeySmooth :=
  typeOneKeySmooth_of_off_origin (typeOneKey_off_of angularFactor_contDiffOn)
    (fun P D κ σ hP hD hκ h1 => typeOneKey_origin joinedSplineSmooth joinedSplineGradSlopeBound_closed
      splineDerivatives_holds P D κ σ hP hD hκ h1)

/-- The key fields with `κ.label.1 = 0` are `C¹` with a gradient that is Lipschitz on every ball.
This is `TypeTwoKeySmooth`, the statement `IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ)` for the
keys of the second kind. The proof is `typeTwoKeySmooth_of` applied to the regularity away from the
origin (`typeTwoKey_offOrigin_of`) and in a ball around the origin (`typeTwoKey_near_origin_of`). -/
theorem typeTwoKeySmooth_closed : TypeTwoKeySmooth :=
  typeTwoKeySmooth_of
    (fun P D κ σ hP hD hκ h2 => typeTwoKey_offOrigin_of joinedSplineSmooth splineDerivatives_holds
      joinedSplineGradSlopeBound_closed originProfileSmooth P D κ σ hP hD hκ h2)
    (fun P D κ σ hP hD hκ h0 => typeTwoKey_near_origin_of joinedSplineSmooth joinedSplineGradSlopeBound_closed
      P D κ σ hP hD hκ h0)

theorem framedDivergenceFormula_closed : FramedDivergenceFormula :=
  fun P κ σ U _y hP hy hU => complexDivergence_framedField_offAxis P hP κ σ U (Or.inr hy) hU

/-- Every key field is divergence free: `complexDivergence (keyVector P κ (D.amp κ) σ) y = 0` at
every `y`. This is `KeyDivergenceFree`, for shape parameters `P`, time field data `D` and a key `κ`
of `D`. The proof is `keyDivergenceFree_of` applied to the divergence formula
`framedDivergenceFormula_closed`, `joinedSplineSmooth`, `typeOneKeySmooth_closed` and
`typeTwoKeySmooth_closed`. -/
theorem keyDivergenceFree_closed : KeyDivergenceFree :=
  keyDivergenceFree_of framedDivergenceFormula_closed joinedSplineSmooth typeOneKeySmooth_closed
    typeTwoKeySmooth_closed

/-- A shape field has a finite expansion in harmonics. This is `FieldHarmonicExpansion`: if the
finite set `S` contains `harmonicsOf P.azimuthOrder D` and is closed under negation, then
`Bridge.IsHarmonicExpansion S (shapeInfoField P D) (shapeHess P D)`. The proof is
`fieldHarmonicExpansion_of_spans` applied to the expansion of the field (`fieldSpan_of_keys`) and of
its gradient (`gradientSpan_of_keySmooth`). -/
theorem fieldHarmonicExpansion_closed : FieldHarmonicExpansion :=
  fieldHarmonicExpansion_of_spans fun P D S hP hD hS hSy =>
    ⟨fieldSpan_of_keys P D S hD hS hSy,
      gradientSpan_of_keySmooth typeOneKeySmooth_closed typeTwoKeySmooth_closed P D S hP hD hS hSy⟩

/-- The structure `ShapeParts` of 33 propositions on splines, jets, key fields and shape fields
holds. The proof gives each field by its theorem. The decay of the key fields and the statements on
a shape field (smoothness, divergence, weak second derivative, decay, actuator shape) are derived
from `typeOneKeySmooth_closed`, `typeTwoKeySmooth_closed` and `keyDivergenceFree_closed`. -/
theorem shapeParts_closed : ShapeParts where
  log_phase := logPhaseIsRadial
  origin_profile := originProfileSmooth
  spline_smooth := joinedSplineSmooth
  spline_slope_bound := joinedSplineGradSlopeBound_closed
  spline_derivatives := splineDerivatives_holds
  spline_reflection := splineReflection
  spline_conjugation := splineConjugation
  agreement_rules := splineAgreementRules
  jet_joined := jetSplineJoined
  jet_reflection := jetReflection
  jet_conj_reflection := jetConjReflection_of_jetReflection jetReflection
  jet_start := jetStartVanish
  jet_vanish := jetSplineVanishesFrom
  closure_valid := closureDataValid
  type_one_smooth := typeOneKeySmooth_closed
  type_two_smooth := typeTwoKeySmooth_closed
  type_one_decay := typeOneKeyDecay_of_smooth typeOneKeySmooth_closed
  type_two_decay := typeTwoKeyDecay_of_smooth typeTwoKeySmooth_closed
  key_divergence := keyDivergenceFree_closed
  key_time := keyTimeShift_holds
  key_rotation := keyRotation
  key_flip := keyFlip_holds
  key_conjugate := keyConjugate
  field_smooth := fieldJointSmooth_of typeOneKeySmooth_closed typeTwoKeySmooth_closed
  field_divergence := fieldDivergenceFree_of typeOneKeySmooth_closed typeTwoKeySmooth_closed keyDivergenceFree_closed
  field_weak_hessian := fieldWeakSecondDeriv_of typeOneKeySmooth_closed typeTwoKeySmooth_closed
  field_decay := fieldDecay_of (typeOneKeyDecay_of_smooth typeOneKeySmooth_closed)
    (typeTwoKeyDecay_of_smooth typeTwoKeySmooth_closed) typeOneKeySmooth_closed typeTwoKeySmooth_closed
  field_class := fieldClassInvariant_holds
  field_hess_flip := fieldSecondDerivFlip_holds
  field_modes := fieldModeFormula
  field_expansion := fieldHarmonicExpansion_closed
  compact_support := compactFieldSupport_holds
  actuator_shape := actuatorShape_of (fieldJointSmooth_of typeOneKeySmooth_closed typeTwoKeySmooth_closed)
    (fieldDecay_of (typeOneKeyDecay_of_smooth typeOneKeySmooth_closed)
      (typeTwoKeyDecay_of_smooth typeTwoKeySmooth_closed) typeOneKeySmooth_closed typeTwoKeySmooth_closed)
    compactFieldSupport_holds fieldClassInvariant_holds fieldModeFormula

theorem jetParts_closed : JetParts :=
  ⟨shapeParts_closed, givenJetDataValid⟩

theorem fieldSecondSymmetric_closed : FieldSecondSymmetric :=
  fieldSecondSymmetric_of_smooth typeOneKeySmooth_closed typeTwoKeySmooth_closed

end GivenShape

/-- The integrals of the densities over a period and `ℝ³` are `4π` times the half plane forms. This
is `Bridge.ModeDensityBridgeHolds`: under its symmetry and admissibility hypotheses on the data, for
every perturbation the integrals of `densityPosWith` and `densityNegWith` over `[0, 1] × ℝ³` are
`4π · D.formPos q v G H` and `4π · D.formNeg q v G H`. The proof is `Bridge.modeDensityBridge`
applied to ten bridge lemmas, among them `Bridge.halfPlaneReduction`, `Bridge.modeFlip` and
`Bridge.classSupport`. -/
theorem modeDensityBridge_closed : Bridge.ModeDensityBridgeHolds :=
  Bridge.modeDensityBridge Bridge.halfPlaneReduction Bridge.rotationAverage Bridge.secondDerivEnergyIdentity
    Bridge.modeShiftRotate Bridge.modeShiftRotateTensor Bridge.modeFlip
    (Bridge.classSupport (Bridge.modeOffLattice Bridge.modeShiftRotate Bridge.modeShiftRotateTensor)
      Bridge.labelArithmetic)
    Bridge.labelArithmetic Bridge.modeTermFlip Bridge.stretchFlip

theorem velocitySixthIntegral_closed : Bridge.VelocitySixthIntegralHolds :=
  Bridge.velocitySixthIntegral ⟨4 / 3, sixthPowerGradientBound_four_thirds⟩

/-- The modes of a perturbation have weak derivatives in `z` on every interval `(-h, h)`. This is
`Bridge.ModeHeightDerivHolds`: for almost every `r > 0`, `planeVel ξ v a r` has the weak derivative
`planeVelHeight ξ G a r`, which has the weak derivative `planeVelHeight2 ξ H a r`, and the mode
`(a, 0)` of `G` has the mode `(a, 0, 2)` of `H` as weak derivative. The proof is
`Bridge.modeHeightDeriv` applied to `Bridge.secondDerivEnergyIdentity`. -/
theorem modeHeightDeriv_closed : Bridge.ModeHeightDerivHolds :=
  Bridge.modeHeightDeriv Bridge.secondDerivEnergyIdentity

theorem planeDataFlip_closed : Bridge.PlaneDataFlipHolds :=
  Bridge.planeDataFlip Bridge.traceFlip Bridge.traceMatch modeHeightDeriv_closed Bridge.modeFlip

theorem stripDataFlip_closed : Bridge.StripDataFlipHolds :=
  Bridge.stripDataFlip planeDataFlip_closed Bridge.stripMomentTrace Bridge.traceHeight modeHeightDeriv_closed
    Bridge.secondDerivEnergyIdentity velocitySixthIntegral_closed

theorem cornerDataFlip_closed : Bridge.CornerDataFlipHolds :=
  Bridge.cornerDataFlip Bridge.modeFlip Bridge.modeShiftRotate Bridge.modeShiftRotateTensor Bridge.cornerFlip
    Bridge.cornerMatch Bridge.cornerTrace Bridge.traceHeight modeHeightDeriv_closed Bridge.secondDerivEnergyIdentity
    Bridge.traceFlip Bridge.traceMatch

/-- For a scalar even under the reflection, the modes `ξ` and `flipLabel ξ` have the same trace on
`z = 0`. This is `Bridge.ScalarPlaneFlipHolds`: for a periodic `q` with weak gradient `dq`, square
integrable on balls over a period, with `q σ (flipPoint y) = q σ y` almost everywhere, the two
values of `upperTrace` agree for almost every `r > 0` and every `h > 0`. The proof is
`Bridge.scalarPlaneFlip` applied to `Bridge.traceFlip`, `Bridge.traceMatch` and
`Bridge.scalarHeightDeriv`. -/
theorem scalarPlaneFlip_closed : Bridge.ScalarPlaneFlipHolds :=
  Bridge.scalarPlaneFlip Bridge.traceFlip Bridge.traceMatch Bridge.scalarHeightDeriv

section Closure

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- If `CellLayerParts` holds, data with the cell hypothesis have the five junction facts
`CellJunctions`. The conclusion is `CellJunctions D R e T`, and the hypotheses on the data are
`CellHypothesis D X R T e`, `GivenShape.ShapeValuesFacts D` and
`CellLayerEntryConditions D R T e Y`. The proof reads `FieldRegular`, `AssemblyRegular` and
`AssemblyConditions` off these hypotheses, and then each junction fact (unresolved modes, exterior,
pressure, residual bound of each cell, tree state) follows from parts of `CellLayerParts`. -/
theorem cellJunctions_of_parts (hW : CellLayerParts) (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R) (e : ℝ)
    (h : CellHypothesis D X R T e) (hT : GivenShape.ShapeValuesFacts D) (Y : CellLayerEntries D R T)
    (hY : CellLayerEntryConditions D R T e Y) : CellJunctions D R e T := by
  obtain ⟨F, S, Hs, hSR, -⟩ := h.given_shape
  have hJR := GivenShape.givenJetEntry_of_scaled hW.scaled_jets D X F S hSR
  have hsymF := GivenShape.givenSecondSymmetric_of_jets GivenShape.jetParts_closed
    GivenShape.fieldSecondSymmetric_closed _ X F S.toJets hJR
  have hsym : ∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u := by
    intro σ y u w
    rw [hSR.givenHess_eq]
    unfold GivenShape.knotZeroHess KnotZero.zeroOn
    split_ifs
    · rfl
    · exact hsymF σ y u w
  have hL : LayerJunctionFacts D X :=
    layerJunctionFacts_of_hypothesis GivenShape.jetParts_closed hW.scaled_jets D X R T e h hT
  have hLF := GivenShape.layerShapeFacts_of_scaled GivenShape.jetParts_closed hW.scaled_jets D X F S hSR
  have hadm := admissible_of_hypothesis hW.instance_parts D X R T e h hL
  obtain ⟨B, hB⟩ := hL.model_state
  obtain ⟨BT, hBT⟩ := h.bound_valueSets
  have hbm := GivenShape.boundsMeasurable_of_entry ScalarShape.chartBoundFacts D BT hBT
  obtain ⟨E, hE⟩ := h.continuum_conditions_given.coefficients
  have hCL : CoefficientLowerBounds D D.coercivity :=
    coefficientLowerBounds_of_entries D E hE h.box_uniform.c_eq hadm
  have hN : FormNegFinite D D.coercivity :=
    hW.form_negative D _ B (by have := h.azimuth_ge; omega) hCL hB
  have hact : ∀ i, ∃ S : Finset (ℤ × ℤ), Instance.ActuatorShapeFacts D.azimuthOrder S (D.cert.actuator i) :=
    fun i => ⟨X.actuatorModes i, hL.actuator_shape i⟩
  have hFR : Assembly.FieldRegular D :=
    { mesh_valid := h.mesh_valid
      azimuth_pos := by have := h.azimuth_ge; omega
      model_state := ⟨B, hB⟩
      model_harmonics := hLF.model_harmonics
      hessian_symmetric := hsym
      admissible := hadm
      bounds_measurable := hbm
      mode_class := h.mode_class
      actuators := hact }
  have hAR : Assembly.AssemblyRegular D R := ⟨hFR, hY.charges_regular,
    fun K g ι a b => ⟨(h.cell_conditions.pair_profile_regular K g ι).1 a b,
      (h.cell_conditions.pair_profile_regular K g ι).2.elim fun c hc => ⟨c, fun p hp => hc p hp a b⟩⟩, hY.leaves⟩
  have htf := hW.true_field D hFR
  have hAM : Assembly.AmplitudesMeasurable D :=
    ⟨fun q hq β => (hbm q hq).amplitudes_measurable β, fun q hq => (hbm q hq).sups_measurable⟩
  have hAC : Assembly.AssemblyConditions D R Y.assembly Y.coupling Y.rows :=
    { mesh_valid := h.mesh_valid
      cell_conditions := h.cell_conditions
      coefficient_bounds := hCL
      charges_regular := hY.charges_regular
      regular := hAR
      amplitudes_measurable := hAM
      admissible := hadm
      model_state := ⟨B, hB⟩
      row_values := ⟨_, h.instance_entry.rows.values⟩
      potential := hY.potential h.mesh_valid h.cell_conditions hLF.model_harmonics ⟨B, hB⟩ hFR.azimuth_pos
        hY.charges_regular hAR hFR.hessian_symmetric
      pairing := hY.pairing
      rows := hY.rows
      row_functionals := hY.row_functionals
      tails := hY.tails
      top_block := hY.top_block
      elimination := hY.elimination
      rows_gauge_blind := hY.rows_gauge_blind
      rows_head_blind := hY.rows_head_blind
      pressure_blind := hY.pressure_blind }
  have hPF : Assembly.PressureFacts D := ⟨⟨B, hB⟩, h.box_uniform.model_eq, h.mode_class, hL.flip_model, hact⟩
  obtain ⟨ep, hsur, -⟩ := h.pair_surrogate
  have hRec : PressureRecovered D := hW.pressure D hPF
  have hFlip : Assembly.ChosenPressureFlips D := hW.pressure_flip D hPF
  have hRF : Assembly.RowsMatchFields D R T Y.rows :=
    hW.rows_fields D R e T Y.rows h.mode_class h.mesh_valid h.cell_conditions hW.relations
      Bridge.stripMomentTrace Bridge.traceMatch Bridge.traceHeight Bridge.cornerTrace Bridge.cornerMatch
      modeHeightDeriv_closed stripDataFlip_closed cornerDataFlip_closed scalarPlaneFlip_closed hPF
      hY.gauge_keys hY.real_keys (hW.field_gauge D R T hY.gauge_keys.values) hY.gauge_transport hY.tree_rows
  have hstretch : Assembly.ExteriorStretchCharged D Y.exterior.charges :=
    hW.exterior_stretch D Y.exterior hFR htf ⟨B, hB⟩ hLF.model_harmonics
      (hW.exterior_values ScalarShape.chartBoundFacts D Y.farField hY.far_field_given)
      hY.exterior_stretch_const hY.exterior_cover
  refine
    { off_modes := hW.off_modes D R Y.offModes hAR htf hadm h.mesh_valid hY.off_mode_cover
      exterior := hW.exterior D Y.exterior hFR htf hadm h.mode_class h.mesh_valid hN h.box_uniform.c_eq
        hY.exterior_cover hstretch
      pressure := hRec
      cell_residual := hW.residual D R Y.assembly Y.coupling T Y.rows hN h.box_uniform.c_eq hsur.slack_weight_pos hAC
        (hW.states_in D R e T Y.rows h.mesh_valid h.cell_conditions hY.tree_rows hRF)
      tree_state := hW.tree_state D R e T Y.rows h.cell_conditions hY.gauge_keys hY.tree_rows
        (hW.rows_state D R T Y.rows hPF hRec hFlip hRF) hFlip }

/-- If `CellLayerParts` holds, data with the cell hypothesis satisfy the extended coercive clause.
The hypotheses on the data are `CellHypothesis D X R T e`, the shape facts, the entry conditions,
nonnegative radii of the adjoint set, `weightFn ≤ weightMax`, the bound of the actuators, admissible
weights for the model and the two inequalities for `coerciveL2` and `coercivePin`; the conclusion is
`CoerciveWeak.ExtendedCoerciveClause D.cert`. The proof is `extendedCoerciveClause_of_cellLayer`
applied to `modeDensityBridge_closed`, the parts of `CellLayerParts` and the junction facts of
`cellJunctions_of_parts`. -/
theorem extendedCoerciveClause_of_parts (hW : CellLayerParts) (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R) (e : ℝ)
    (h : CellHypothesis D X R T e) (hT : GivenShape.ShapeValuesFacts D) (Y : CellLayerEntries D R T)
    (hY : CellLayerEntryConditions D R T e Y)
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
    CoerciveWeak.ExtendedCoerciveClause D.cert := by
  have hL : LayerJunctionFacts D X :=
    layerJunctionFacts_of_hypothesis GivenShape.jetParts_closed hW.scaled_jets D X R T e h hT
  exact extendedCoerciveClause_of_cellLayer modeDensityBridge_closed hW.actuator_pairing hW.form_negative
    hW.initial_state hW.state_certificate hW.pair_shares hW.credit_leaves hW.support_radius hW.cell_form
    hW.row_shares hW.instance_parts ScalarShape.chartBoundFacts D X R T e h GivenShape.jetParts_closed
    hW.scaled_jets hT (cellJunctions_of_parts hW D X R T e h hT Y hY) hrad hwup
    (fun i => (hL.actuator_shape i).measurable) (fun i => (hL.actuator_shape i).periodic) hnorm hm hL2 hPin

end Closure

end CertCell

end Breakdown
