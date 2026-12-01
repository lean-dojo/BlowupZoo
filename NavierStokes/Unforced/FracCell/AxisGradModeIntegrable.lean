/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree
public import NavierStokes.Unforced.FracCell.RadialTrace

/-!
# The gradient modes are integrable on the rectangle of a cell that touches the axis

## Motivation

The relation for the strain moments on the faces of a cell (`faceTraceFree_of` in
`NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree`) and the row values of a layout take
one fact as a hypothesis: on a cell that touches the axis the angular modes of the gradient are
integrable on the rectangle of the cell in `(r, z)`, without the weight `r`. This module
records that the fact holds. It serves the analogue with fractional dissipation
(question `unforced`).

## The idea

For a field of second order `(v, G, H)` the modes `gradMode m n G a b` are integrable on the
rectangle of every cell box. This is the lemma `grad_int` of the module `RadialTrace`. The
proof here is one line; it does not use that the cell touches the axis.

## Main results

* **all** `Breakdown.CellCert.CellFormula.axisGradModeIntegrable_holds`:
  `AxisGradModeIntegrableStatement` holds: for every field of second order, every cell box `K`
  with `K.r₁ = 0`, and all `n`, `a`, `b`, the function `gradMode m n G a b` is integrable on
  `K.rect`.

This is the only declaration of the module.

## Relations

The statement `Breakdown.CellCert.CellFormula.AxisGradModeIntegrableStatement` is in
`NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree`. The proof is
`Breakdown.CellCert.CellEnergy.RadialTraceInternal.grad_int` of
`NavierStokes.Unforced.FracCell.RadialTrace`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.LayoutRowValue`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.CellFormula

theorem axisGradModeIntegrable_holds : AxisGradModeIntegrableStatement := by
  intro m v G H hs K hK _ n a b
  exact Breakdown.CellCert.CellEnergy.RadialTraceInternal.grad_int hs K hK a b n

end Breakdown.CellCert.CellFormula
