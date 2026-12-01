/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDensityModesCoupling
public import NavierStokes.Unforced.FracCell.CellDensityModesTurn

/-!
# The density of the form on a cell, integrated mode by mode

## Motivation

The bound for one cell compares the part of the quadratic form on the cell with the cell form,
which is written in the angular modes of the perturbation. The first step is to rewrite the
integral of the density of the form over the solid of the cell as an integral over the
rectangle of the cell in `(r, z)` of a sum over the modes (`CellDensityModesStatement`). This
module joins the three parts of that step. It serves the analogue with fractional dissipation
(question `unforced`).

## The idea

The solid of a cell box is the set `r ∈ [r₁, r₂]`, `|z| ∈ [z₁, z₂]`: two rings, mirror images
of each other. The density is integrable on the solid. It takes the same value at a point and
at its mirror image, so the integral over the solid is twice the integral over the upper ring.
In cylindrical coordinates the upper ring is the rectangle times a circle, with the weight `r`.
On almost every circle the integral of the density in the angle is `2π` times a sum over the
angular modes, by the identity of Parseval on the circle; this is `DensitySliceStatement`, which
stays a hypothesis here. The two factors give `4π`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.cellDensityModes_of`: `DensitySliceStatement` implies
  `CellDensityModesStatement`: for `1 < α < 5/4`, form data `c`, a cell box `K` with an
  axisymmetric weight and a mirror symmetric model on `K`, `K.solid ⊆ c.cellRegion`, and an
  admissible tuple `x`,
  `∫_{K.solid} localDensity = 4π ∫_{K.rect} r (∑_n modeLocalDensity n + modeCoupling + A)`, where
  `A = ∑_i κ_i · modeFieldPair c G (c.modelActuatorGrad i)`, and for each `i`
  `∫_{K.solid} ⟨G, modelPinField_i⟩ = 4π ∫_{K.rect} r · modeFieldPair c G (c.modelPinField i)`.

This is the only declaration of the module.

## Relations

The module composes `Breakdown.CellCert.CellAnalysis.cellDensityModes_of_parts` with
`Breakdown.CellCert.CellAnalysis.densityIntegrable_of`,
`Breakdown.CellCert.CellAnalysis.jFormIntegrable`,
`Breakdown.CellCert.CellAnalysis.densityMirror_of` and
`Breakdown.CellCert.CellAnalysis.gradientMirror`. The statement
`Breakdown.CellCert.CellAnalysis.CellDensityModesStatement` is in
`NavierStokes.Unforced.FracCell.StCellBound`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

`Breakdown.CellCert.CellAnalysis.DensitySliceStatement` is a hypothesis here. It is closed in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`
(`Breakdown.CellCert.CellAnalysis.densitySlice_holds`).
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

theorem cellDensityModes_of (h₃ : DensitySliceStatement) : CellDensityModesStatement :=
  cellDensityModes_of_parts (densityIntegrable_of jFormIntegrable) (densityMirror_of gradientMirror) h₃

end CellAnalysis

end CellCert

end Breakdown
