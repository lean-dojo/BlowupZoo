/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.ShapeScalarStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The bounds and the speeds of a cell layer are measurable functions

The bridge to the half plane needs the pointwise bounds of the model and the speeds of the piece
weights to be measurable functions. If they are evaluations of chart bounds
(`IsBoundValuesEntry D B`) and `ChartBoundFacts` holds,
`Breakdown.CertCell.GivenShape.boundsMeasurable_of_entry` gives
`Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)` for every parameter `q` of the
certificate. `Breakdown.CertCell.cellJunctions_of_parts` and
`Breakdown.CertCell.densityIdentity_of_hypothesis` use it.

## Motivation

The bridge from the integrals over space and time to the forms on the half plane, and the
assembly of the cell layer, take as a hypothesis that the pointwise bounds of the model
(amplitude bounds of each harmonic, suprema of the vorticity and of its gradient) and the
speeds of the piece weights are measurable functions (`Bridge.HasMeasurableBoundData`). In a
cell system these functions are given by chart bounds. This module derives their
measurability. It serves the coercive clause of the extended certificate in the cell layer
(question `unforced`).

## The idea

A chart bound (`ScalarShape.ChartBound`) is a function on space of the form
`t ^ a (1 - t) ^ d · s(t, x)` away from the origin, with a fixed value at the origin, where
`t` is the chart time, `x = y₂ / ‖y‖` and `s` is constant on the cells of a tensor mesh, with
separate values for the upper and the lower half space. `ScalarShape.ChartBoundFacts` says
that every chart bound is measurable, invariant under rotations about the axis, and
compatible with the flip. If each bound of the harmonics and each speed is the evaluation of
a chart bound, the measurability clause of the facts gives the claim field by field.

## Main results

* **all** `Breakdown.CertCell.GivenShape.measurableBoundData_of_valueSets`: assume
  `ScalarShape.ChartBoundFacts`. For piece weights `m`, bound values `T`, chart parameters `P`
  and chart bounds `epsSpeed`, `muSpeed` such that the speeds of the pieces of `m` are the
  evaluations of these chart bounds at `P`: `Bridge.HasMeasurableBoundData m T.bounds`.
* **all** `Breakdown.CertCell.GivenShape.boundsMeasurable_of_entry`: assume
  `ScalarShape.ChartBoundFacts`. For cell layer data `D` and an entry `B` with
  `IsBoundValuesEntry D B`, every parameter `q` in `D.cert.params` satisfies
  `Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)`.

## Relations

`Breakdown.CertCell.ScalarShape.ChartBoundFacts` is defined in
`NavierStokes.Unforced.CertCell.ShapeScalarStatements` and proved in
`NavierStokes.Unforced.CertCell.ScalarPlaneMin`
(`Breakdown.CertCell.ScalarShape.chartBoundFacts`). The second theorem is used by
`Breakdown.CertCell.cellJunctions_of_parts` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and by
`Breakdown.CertCell.densityIdentity_of_hypothesis` in
`NavierStokes.Unforced.CertCell.TopStatements`.

## What stays open

That the bounds and the speeds of the data are evaluations of chart bounds
(`IsBoundValuesEntry`) is a hypothesis; a cell system supplies it (clause `bound_valueSets`
of the cell hypothesis). The facts about chart bounds are proved in the library.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (ChartParams)

/-- If `ScalarShape.ChartBoundFacts` holds, speeds and bounds that are evaluations of chart bounds
are measurable functions. Precisely, for piece weights `m`, bound values `T`, chart parameters `P`
and chart bounds `epsSpeed`, `muSpeed` with `(m.epsP β).speed = (epsSpeed β).eval P` and
`(m.muP β).speed = (muSpeed β).eval P` for all `β`, `Bridge.HasMeasurableBoundData m T.bounds`
holds. -/
theorem measurableBoundData_of_valueSets (hcb : ScalarShape.ChartBoundFacts) {C : Type} {nE nM : ℕ}
    (m : PieceWeights C nE nM) (T : ScalarShape.BoundValues) (P : ChartParams)
    (epsSpeed : Fin nE → ScalarShape.ChartBound) (muSpeed : Fin nM → ScalarShape.ChartBound)
    (heps : ∀ β, (m.epsP β).speed = (epsSpeed β).eval P) (hmu : ∀ β, (m.muP β).speed = (muSpeed β).eval P) :
    Bridge.HasMeasurableBoundData m T.bounds where
  eps_speed_measurable β := by
    rw [heps β]
    exact (hcb P (epsSpeed β)).1
  mu_speed_measurable β := by
    rw [hmu β]
    exact (hcb P (muSpeed β)).1
  amplitudes_measurable β :=
    ⟨(hcb T.chart (T.ampW β)).1, (hcb T.chart (T.ampGradW β)).1, (hcb T.chart (T.ampVort β)).1,
      (hcb T.chart (T.ampGradVort β)).1⟩
  sups_measurable := ⟨(hcb T.chart T.supVort).1, (hcb T.chart T.supGradVort).1⟩

/-- If `ScalarShape.ChartBoundFacts` holds, the bounds and the speeds of cell layer data `D` with a
bound values entry are measurable functions. Precisely, if `IsBoundValuesEntry D B`, then
`Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)` for every `q` in `D.cert.params`. Here
`IsBoundValuesEntry D B` says that for such `q` the bounds `D.bounds q` and the speeds of the pieces
`D.pieces q` are evaluations of the chart bounds of `B`. -/
theorem boundsMeasurable_of_entry (hcb : ScalarShape.ChartBoundFacts) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (B : BoundValuesEntry D) (hB : IsBoundValuesEntry D B) :
    ∀ q ∈ D.cert.params, Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q) := by
  intro q hq
  rw [hB.bounds_eq q hq]
  exact measurableBoundData_of_valueSets hcb (D.pieces q) (B.valueSets q) B.speedChart B.epsSpeed B.muSpeed
    (hB.eps_speed_eq q hq) (hB.mu_speed_eq q hq)

end GivenShape

end CertCell

end Breakdown
