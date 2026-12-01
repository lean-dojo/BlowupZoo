/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.MatrixFacts
public import NavierStokes.Unforced.CellReduction.SliceSupNorm
public import NavierStokes.Unforced.CellReduction.SliceSupNormSmooth
public import NavierStokes.Unforced.CellReduction.SliceSupNormMollify
public import NavierStokes.Unforced.CellReduction.PerturbationSlice
public import NavierStokes.Unforced.CellReduction.EnergyBounds
public import NavierStokes.Unforced.CellReduction.CubicWeightProduct
public import NavierStokes.Unforced.CellReduction.PeriodGlue
public import NavierStokes.Unforced.CellReduction.FrozenIntegrand
public import NavierStokes.Unforced.CellReduction.GapSupTerm
public import NavierStokes.Unforced.CellReduction.GapGradTerm
public import NavierStokes.Unforced.CellReduction.ShiftSupTerm
public import NavierStokes.Unforced.CellReduction.ShiftGradTerm
public import NavierStokes.Unforced.CellReduction.StrainTerm
public import NavierStokes.Unforced.CellReduction.GapTransferBridge
public import NavierStokes.Unforced.CellReduction.FormShiftBridge
public import NavierStokes.Unforced.CellReduction.FrozenFormBridge

/-!
# The bridges for `gap_transfer`, `form_shift` and `frozen_form`, put together

Each statement of the reduction is proved in a module of its own, from others that it takes as
hypotheses, and here they are fed into each other.
`Breakdown.CertReduction.gapTransferBridgeHolds_proof` and
`Breakdown.CertReduction.formShiftBridgeHolds_proof` are the bridges for `gap_transfer` and
`form_shift`: the standing assumptions and the bounded numbers give the clause.
`Breakdown.CertReduction.frozenFormBridgeHolds_of_convection` gives the bridge for `frozen_form` if
the convection identity holds. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` uses
the three.

## Motivation

The statements of the reduction are proved one per module, each from others that it takes
as hypotheses. Which order closes them? This module feeds them into each other. It closes
the bridges for the clauses `gap_transfer` and `form_shift` of the extended certificate, and
the bridge for `frozen_form` up to the convection identity. It serves the cell layer, in the
proof that a cell system gives an extended certificate (question `unforced`).

## The idea

The module contains no analysis. The pointwise bound of a field and the slices of a
perturbation give the energy bounds. With the matrix facts these give the terms with a
bounded piece; with the cubic weight product and the inequalities over a period they give
the terms with a gradient piece. The two kinds of terms give the bridges for `gap_transfer`
and `form_shift`. The convection identity gives the strain term, which with the frozen
integrand and the gradient term gives the bridge for `frozen_form`.

## Main results

* **all** `Breakdown.CertReduction.gapTransferBridgeHolds_proof`,
  `Breakdown.CertReduction.formShiftBridgeHolds_proof`: the propositions
  `GapTransferBridgeHolds` and `FormShiftBridgeHolds`: for all extended certificate data and
  shift pieces, the standing assumptions and the bounded numbers give the clause.
* **all** `Breakdown.CertReduction.frozenFormBridgeHolds_of_convection`: from
  `ConvectionIdentityHolds`, the proposition `FrozenFormBridgeHolds`.
* **all** `Breakdown.CertReduction.energyBoundsHolds_proof`: the proposition
  `EnergyBoundsHolds`.
* **all** `Breakdown.CertReduction.gapSupTermHolds_proof`,
  `Breakdown.CertReduction.gapGradTermHolds_proof`,
  `Breakdown.CertReduction.shiftSupTermHolds_proof`,
  `Breakdown.CertReduction.shiftGradTermHolds_proof`: the four term estimates.
* **all** `Breakdown.CertReduction.sliceSupNormHolds_proof`: the proposition
  `SliceSupNormHolds`.

## Relations

The propositions are stated in `NavierStokes.Unforced.CellReduction.ReductionStatements`.
The module imports the seventeen modules that prove them, among them
`NavierStokes.Unforced.CellReduction.EnergyBounds`,
`NavierStokes.Unforced.CellReduction.GapTransferBridge`,
`NavierStokes.Unforced.CellReduction.FormShiftBridge` and
`NavierStokes.Unforced.CellReduction.FrozenFormBridge`.
From them it uses `Breakdown.CertReduction.matrixFacts`,
`Breakdown.CertReduction.perturbationSliceHolds`,
`Breakdown.CertReduction.cubicWeightProductHolds`, `Breakdown.CertReduction.periodGlue`,
`Breakdown.CertReduction.frozenIntegrand` and `Breakdown.CertReduction.strainTerm_of`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` uses the three bridges, with
`Breakdown.CertReduction.convectionIdentity_holds` for the third, and
`Breakdown.CertReduction.energyBoundsHolds_proof`.

## What stays open

The bridge for `frozen_form` takes the convection identity as a
hypothesis here; `NavierStokes.Unforced.CellReduction.ConvectionIdentityClosed` proves it.
The bridges turn numbers into clauses; the numbers are conditions of the cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertReduction

/-- A field `w` on `ℝ³` with weak derivatives satisfies `|w|² ≤ (1/2π) √(∫ matSq G) √(∫ |tr H|²)`
almost everywhere. Here `G` is the weak gradient and `H` the weak second derivative, `∫ |w|⁶`,
`∫ matSq G` and `∫ |tr H|²` are finite, and the statement is the proposition `SliceSupNormHolds`.
The proof is `sliceSupNorm_of` applied to `smoothSupNormBound`, the bound for smooth fields, and
`weakFieldMollify`, the approximation by smooth fields. -/
theorem sliceSupNormHolds_proof : SliceSupNormHolds :=
  sliceSupNorm_of smoothSupNormBound weakFieldMollify

/-- The three energy bounds of the reduction hold (`EnergyBoundsHolds`). Two of them bound `|v|²`
for a slice of a perturbation and `|w|²` for a profile field, almost everywhere, by a constant times
the energy; the third bounds `w₀ ∫∫ matSq G` over a period by the weighted energy. The proof is
`energyBounds_of` applied to `sliceSupNormHolds_proof` and `perturbationSliceHolds`. -/
theorem energyBoundsHolds_proof : EnergyBoundsHolds :=
  energyBounds_of sliceSupNormHolds_proof Breakdown.CertReduction.perturbationSliceHolds

theorem gapSupTermHolds_proof : GapSupTermHolds :=
  gapSupTerm_of Breakdown.CertReduction.matrixFacts energyBoundsHolds_proof

theorem gapGradTermHolds_proof : GapGradTermHolds :=
  gapGradTerm_of Breakdown.CertReduction.perturbationSliceHolds energyBoundsHolds_proof Breakdown.CertReduction.cubicWeightProductHolds
    Breakdown.CertReduction.periodGlue

theorem shiftSupTermHolds_proof : ShiftSupTermHolds := shiftSupTerm_of Breakdown.CertReduction.matrixFacts

theorem shiftGradTermHolds_proof : ShiftGradTermHolds :=
  shiftGradTerm_of energyBoundsHolds_proof Breakdown.CertReduction.cubicWeightProductHolds

/-- The bridge for the clause `gap_transfer` holds for all extended certificate data and shift
pieces. It says that `BridgeStanding` and `GapTransferBounded` give `GapTransferClause`, which
bounds `∫∫ |G (W - Wₘ) + (∇W - ∇Wₘ) v|²` over a period by `gapSize²` times the weighted energy, for
every perturbation. The proof is `gapTransferBridge_of` applied to `gapSupTermHolds_proof`,
`gapGradTermHolds_proof` and `periodGlue`. -/
theorem gapTransferBridgeHolds_proof : GapTransferBridgeHolds :=
  gapTransferBridge_of gapSupTermHolds_proof gapGradTermHolds_proof Breakdown.CertReduction.periodGlue

/-- The bridge for the clause `form_shift` holds for all extended certificate data and shift pieces.
It says that `BridgeStanding` and `FormShiftBounded` give `FormShiftClause`: the frozen form at the
profile minus the frozen form at the model is at least `-formShift` times the stationary energy. The
proof is `formShiftBridge_of` applied to `frozenIntegrand`, `shiftSupTermHolds_proof`,
`shiftGradTermHolds_proof` and `periodGlue`. -/
theorem formShiftBridgeHolds_proof : FormShiftBridgeHolds :=
  formShiftBridge_of Breakdown.CertReduction.frozenIntegrand shiftSupTermHolds_proof shiftGradTermHolds_proof
    Breakdown.CertReduction.periodGlue

/-- If the convection identity `ConvectionIdentityHolds` holds, so does the bridge for the clause
`frozen_form`. The bridge says that `BridgeStanding` and `FrozenFormBounded` give
`FrozenFormClause`: the frozen form at the model is at least `-modelFormBound` times the stationary
energy. The proof is `frozenFormBridge_of` applied to `frozenIntegrand`, `strainTerm_of` of the
identity, `shiftGradTermHolds_proof` and `periodGlue`. -/
theorem frozenFormBridgeHolds_of_convection (hconv : ConvectionIdentityHolds) :
    FrozenFormBridgeHolds :=
  frozenFormBridge_of Breakdown.CertReduction.frozenIntegrand (Breakdown.CertReduction.strainTerm_of hconv)
    shiftGradTermHolds_proof Breakdown.CertReduction.periodGlue

end CertReduction

end Breakdown
