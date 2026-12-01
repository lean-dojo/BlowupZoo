/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellLayerJunctions
public import NavierStokes.Unforced.CertCell.ShapeJetScaledAgree
public import NavierStokes.Unforced.CertCell.ShapeJetScaledValid
public import NavierStokes.Unforced.CertCell.CellLayerConclusion
public import NavierStokes.Unforced.CertCell.FormNegativeFinite
public import NavierStokes.Unforced.CertCell.RowSharesInstance
public import NavierStokes.Unforced.CertCell.ShapeSupportRadius
public import NavierStokes.Unforced.CertCell.EnergyLeafBound
public import NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.LabelModeFacts
public import NavierStokes.Unforced.CertCell.LabelResolvedEnergy
public import NavierStokes.Unforced.CertCell.LowSlotFormValue
public import NavierStokes.Unforced.CertCell.PeriodicSecondOrder
public import NavierStokes.Unforced.CertCell.HarmonicSideData
public import NavierStokes.Unforced.CertCell.CreditPatchBound
public import NavierStokes.Unforced.CertCell.CreditEvalLinks
public import NavierStokes.Unforced.CertCell.AssemblyTrueRegular
public import NavierStokes.Unforced.CertCell.AssemblyExteriorNonneg
public import NavierStokes.Unforced.CertCell.AssemblyExteriorStretch
public import NavierStokes.Unforced.CertCell.AssemblyExteriorValueSetsProof
public import NavierStokes.Unforced.CertCell.AssemblyLinkPressure
public import NavierStokes.Unforced.CertCell.AssemblyAnnihilatorGradient
public import NavierStokes.Unforced.CertCell.AssemblyHarmonicAnnihilator
public import NavierStokes.Unforced.CertCell.AssemblyFlipAverage
public import NavierStokes.Unforced.CertCell.AssemblyRemainderAnnihilates
public import NavierStokes.Unforced.CertCell.AssemblyRemainderRegular
public import NavierStokes.Unforced.CertCell.PatchCreditLinks
public import NavierStokes.Unforced.CertCell.CouplingInverseCredit
public import NavierStokes.Unforced.CertCell.PatchTraceBound
public import NavierStokes.Unforced.CertCell.TailExteriorLinks
public import NavierStokes.Unforced.CertCell.TailSquareModes
public import NavierStokes.Unforced.CertCell.TailSquareSmooth
public import NavierStokes.Unforced.CertCell.TailFlipDecay
public import NavierStokes.Unforced.CertCell.AssemblyPressureFlip
public import NavierStokes.Unforced.CertCell.HarmonicRelations

/-!
# The parts of the cell layer that are proved from the lemmas of the folder

Of the 25 propositions of `CellLayerParts`, fourteen follow directly from the end theorems of the
modules of the folder. `Breakdown.CertCell.cellLayerParts_of_cell` proves these and reduces the
structure to eleven hypotheses, such as the residual bound of each cell and the tree state: if they
hold, then `CellLayerParts` holds. Among the theorems proved here are
`Breakdown.CertCell.cellFormAssembly_closed`, `Breakdown.CertCell.pressureRecovery_closed` and
`Breakdown.CertCell.periodicSecondOrder_closed`. `Breakdown.CertCell.cellLayerParts_of_stages` of
`NavierStokes.Unforced.CertCell.CellLayerPartStages` uses the theorem.

## Motivation

`CellLayerParts` has 25 fields. Most of them can be proved directly from the end theorems of
the modules of the folder; eleven need the assembly stages and the tree. This module proves
the first kind and reduces the structure to the eleven others. It serves the cell layer,
which derives the coercive estimate of an extended certificate from a cell system (question
`unforced`).

## The idea

Each theorem is a composition. A perturbation is a periodic field of second order, because
the time integral of its `L⁶` norm is finite and `∫∫ |H|² = ∫∫ |tr H|²`. The cell form
assembly follows from the bound of the energy leaf, which uses the lift of time harmonics to
local fields, the resolved energy of a label and the value of the low slot form. The credit
bound of a patch follows from the trace bound on a patch and the inverse form credit. The
exterior of the mesh is nonnegative once the off-mode condition is sound, by an inequality of
Hardy type on the exterior of a square. The pressure is recovered from five lemmas: a field
orthogonal to all stationary divergence-free test fields is a gradient, and the remainder of
the equation has this property and is regular.

## Main results

* **all** `Breakdown.CertCell.cellLayerParts_of_cell`: if the eleven propositions
  `InitialStateHolds`, `InstancePair.PairSharesFromSurrogateProfiles`,
  `CreditEval.CreditLeavesBoundHolds`, `TailBand.OffModeConditionSound`,
  `Assembly.OffModesVanishHolds`, `CellResidualFromConditions`, `Assembly.TreeStateHolds`,
  `Assembly.RowsMatchFieldsHolds`, `Assembly.RowsMatchStateOfFieldsHolds`,
  `Assembly.CellStateInRowRangeHolds` and `FieldGaugeParts` hold, then `CellLayerParts` holds.
* **all** `Breakdown.CertCell.periodicSecondOrder_closed`: every perturbation `(v, G, H, g)`
  satisfies `CellCalculus.IsPeriodicSecondOrder v G H`.
* **all** `Breakdown.CertCell.cellFormAssembly_closed`: the proposition
  `CellCalculus.CellFormAssemblyStatement`: the residual bounds of all cells give the cell form
  bounds.
* **all** `Breakdown.CertCell.creditPatchBound_closed`,
  `Breakdown.CertCell.creditEvalMatches_closed`: the credit bound of a patch
  (`Bridge.CreditPatchBoundHolds`) and the matching of the credit evaluations
  (`CreditEval.CreditEvalMatchesHolds`).
* **all** `Breakdown.CertCell.exteriorConditionSound_closed`,
  `Breakdown.CertCell.exteriorNonneg_of_offModeSound`: the exterior condition is sound; if the
  off-mode condition is sound too, then `Assembly.ExteriorNonnegHolds`.
* **all** `Breakdown.CertCell.pressureRecovery_closed`: the proposition
  `Assembly.PressureRecoveryHolds`.
* **all** `Breakdown.CertCell.scaledJetParts_closed`: the structure `GivenShape.ScaledJetParts`.

## Relations

The module imports 36 modules and uses, among others,
`Breakdown.CertCell.CellCalculus.cellFormAssembly_of`,
`Breakdown.CertCell.CellCalculus.energyLeafBound_of_periodic`,
`Breakdown.CertCell.CellCalculus.periodicSecondOrder_of_perturbation`,
`Breakdown.CertCell.Bridge.creditPatchBound`, `Breakdown.CertCell.Assembly.trueFieldRegularHolds`
and the three results of `NavierStokes.Unforced.CertCell.CellLayerConclusion`.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` uses `cellLayerParts_of_cell`, and
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses `periodicSecondOrder_closed`,
`creditPatchBound_closed` and `creditEvalMatches_closed`.

## What stays open

The eleven propositions are hypotheses of `cellLayerParts_of_cell`. The next two modules and
`NavierStokes.Unforced.CertCell.CellLayerClosed` prove them.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

/-- The three statements on scaled jets hold together, as the structure `GivenShape.ScaledJetParts`.
Its fields are `JetParts`, `ScaledSplineAgreementHolds` and `ScaledJetDataHolds`. The proof is the
triple of `GivenShape.jetParts_closed`, `GivenShape.scaledSplineAgreementHolds` and
`GivenShape.scaledJetDataHolds`. -/
theorem scaledJetParts_closed : GivenShape.ScaledJetParts :=
  ⟨GivenShape.jetParts_closed, GivenShape.scaledSplineAgreementHolds, GivenShape.scaledJetDataHolds⟩

/-- Every perturbation `(v, G, H, g)` satisfies `CellCalculus.IsPeriodicSecondOrder v G H`. -/
theorem periodicSecondOrder_closed (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) : CellCalculus.IsPeriodicSecondOrder v G H :=
  CellCalculus.periodicSecondOrder_of_perturbation velocitySixthIntegral_closed Bridge.secondDerivEnergyIdentity
    Γ P v G H g hv

/-- The residual bounds of all cells give the bound of every cell by its form. This is
`CellCalculus.CellFormAssemblyStatement`: under `CellCalculusConditions D R`, if every cell `K`
satisfies `IsResidualFormBound D R K (R.cellForm K - energyLeafForm D R K)`, then
`CellFormBoundsHold D R`. The proof is `CellCalculus.cellFormAssembly_of` applied to the bound of
the energy leaf, `CellCalculus.energyLeafBound_of_periodic`, which uses the lift of time harmonics,
the resolved energy of a label and the value of the low slot form. -/
theorem cellFormAssembly_closed : CellCalculus.CellFormAssemblyStatement :=
  CellCalculus.cellFormAssembly_of
    (CellCalculus.energyLeafBound_of_periodic
      (CellCalculus.harmonicEnergyFormValue_of_lift CellCalculus.harmonicLift_holds)
      (CellCalculus.labelResolvedEnergy_holds (CellCalculus.labelModeFacts_holds CellCalculus.harmonicLift_holds))
      CellCalculus.lowSlotFormValue_holds periodicSecondOrder_closed)

/-- The credit form of a patch, at the data of a perturbation, is bounded by an integral of a
velocity mode. This is `Bridge.CreditPatchBoundHolds`: for a credit patch `R` and a perturbation
whose symmetry class contains the reflection, `Coupling.quadForm R.credit (R.data v G) ≤ ∫ p in
R.region, R.charge p * cnormSq (modeVel (flipLabel R.label) v 0 (planePoint p)) * p.1`. The proof is
`Bridge.creditPatchBound` applied to `Bridge.patchCredit`, `Bridge.stripMomentTrace`,
`Bridge.traceHeight` and `modeHeightDeriv_closed`. -/
theorem creditPatchBound_closed : Bridge.CreditPatchBoundHolds :=
  Bridge.creditPatchBound
    (Bridge.patchCredit Coupling.inverseFormCredit
      (Bridge.patchTraceBound planeDataFlip_closed modeHeightDeriv_closed Bridge.traceMatch))
    Bridge.stripMomentTrace Bridge.traceHeight modeHeightDeriv_closed

theorem creditEvalMatches_closed : CreditEval.CreditEvalMatchesHolds :=
  CreditEval.creditEvalMatches periodicSecondOrder_closed
    (CellCalculus.harmonicSideData_holds CellCalculus.harmonicLift_holds) Bridge.traceHeight modeHeightDeriv_closed
    Bridge.stripMomentTrace

/-- On an exterior region, the negative part of the off-mode density integrates to at most the
positive part. This is `TailBand.ExteriorConditionSound`, for admissible weights, an exterior
condition `E`, a perturbation and a mode `ι ∈ E.modes`, where the mode is assumed even under the
reflection when the region is the exterior of a square and the azimuth of `ι` is zero. The proof is
`TailBand.exteriorConditionSound_of_square` applied to the inverse square inequality on the exterior
of a square, `TailBand.modeSquareInverseSquare_of_smooth`. -/
theorem exteriorConditionSound_closed : TailBand.ExteriorConditionSound :=
  TailBand.exteriorConditionSound_of_square
    (TailBand.modeSquareInverseSquare_of_smooth TailBand.squareExteriorSmoothStatement)

/-- If the off-mode condition is sound, the exterior of the mesh is nonnegative. That is,
`TailBand.OffModeConditionSound` implies `Assembly.ExteriorNonnegHolds`: for regular fields,
admissible weights, a mode class, a valid mesh, a finite negative form and an exterior cover with
charged stretch, `ExteriorNonneg D`. The proof is `Assembly.exteriorNonneg_of_sound_of_measurable`
applied to `exteriorConditionSound_closed`, the hypothesis and `TailBand.labelFlipEvenHolds`. -/
theorem exteriorNonneg_of_offModeSound (hS : TailBand.OffModeConditionSound) : Assembly.ExteriorNonnegHolds :=
  fun D X hFR htf hadm hmc hmesh hN hc hX hst =>
    Assembly.exteriorNonneg_of_sound_of_measurable exteriorConditionSound_closed hS TailBand.labelFlipEvenHolds D X
      (fun q hq v G H g hv ι => (htf.2.2.2.2 q hq v G H g hv).1 ι) hFR htf hadm hmc hmesh hN hc hX hst

/-- Under `PressureFacts`, the remainder of the strong equation of an admissible tuple is a periodic
pressure. This is `Assembly.PressureRecoveryHolds`: `Assembly.PressureFacts D` implies
`PressureRecovered D`, that is, `flipAverage x.F` minus the other terms of the equation satisfies
`IsPeriodicPressure`. The proof is `Assembly.pressureRecoveryHolds_of_pressureParts` applied to five
lemmas: `Assembly.annihilatorGradient_holds`, `Assembly.harmonicAnnihilator_holds`,
`Assembly.flipAverageRightSide_holds`, `Assembly.remainderAnnihilates_holds` and
`Assembly.remainderRegular_holds`. -/
theorem pressureRecovery_closed : Assembly.PressureRecoveryHolds :=
  Assembly.pressureRecoveryHolds_of_pressureParts Assembly.annihilatorGradient_holds
    Assembly.harmonicAnnihilator_holds Assembly.flipAverageRightSide_holds Assembly.remainderAnnihilates_holds
    Assembly.remainderRegular_holds

/-- If eleven propositions of the cell layer hold, then all 25 hold, as the structure
`CellLayerParts`. The eleven are `InitialStateHolds`,
`InstancePair.PairSharesFromSurrogateProfiles`, `CreditEval.CreditLeavesBoundHolds`,
`TailBand.OffModeConditionSound`, `Assembly.OffModesVanishHolds`, `CellResidualFromConditions`,
`Assembly.TreeStateHolds`, `Assembly.RowsMatchFieldsHolds`, `Assembly.RowsMatchStateOfFieldsHolds`,
`Assembly.CellStateInRowRangeHolds` and `FieldGaugeParts`. The proof fills the other fields with
theorems proved before, among them `cellFormAssembly_closed`, `pressureRecovery_closed`,
`exteriorNonneg_of_offModeSound` and `Assembly.trueFieldRegularHolds`. -/
theorem cellLayerParts_of_cell (hInit : InitialStateHolds) (hPair : InstancePair.PairSharesFromSurrogateProfiles)
    (hCredit : CreditEval.CreditLeavesBoundHolds)
    (hSound : TailBand.OffModeConditionSound) (hOff : Assembly.OffModesVanishHolds) (hRes : CellResidualFromConditions)
    (hTree : Assembly.TreeStateHolds) (hRF : Assembly.RowsMatchFieldsHolds)
    (hRS : Assembly.RowsMatchStateOfFieldsHolds) (hSI : Assembly.CellStateInRowRangeHolds)
    (hFG : FieldGaugeParts) : CellLayerParts where
  initial_state := hInit
  cell_form := cellFormAssembly_closed
  pair_shares := hPair
  credit_leaves := hCredit
  scaled_jets := scaledJetParts_closed
  actuator_pairing := actuatorPairing_holds
  form_negative := formNegFinite
  state_certificate := stateEnclosureCertificateNonneg_holds
  support_radius := GivenShape.compactFieldSupportRadius_holds
  row_shares := rowSharesOfInstance
  instance_parts := instanceParts_holds
  true_field := Assembly.trueFieldRegularHolds
  off_modes := hOff
  exterior := exteriorNonneg_of_offModeSound hSound
  exterior_stretch := Assembly.exteriorStretchCharged
  exterior_values := Assembly.exteriorValuesChargeHolds
  pressure := pressureRecovery_closed
  residual := hRes
  tree_state := hTree
  rows_fields := hRF
  rows_state := hRS
  states_in := hSI
  field_gauge := hFG
  pressure_flip := fun D hPF => Assembly.chosenPressureFlip_holds D hPF
  relations := CellCalculus.harmonicRelations_holds CellCalculus.harmonicLift_holds

end CertCell

end Breakdown
