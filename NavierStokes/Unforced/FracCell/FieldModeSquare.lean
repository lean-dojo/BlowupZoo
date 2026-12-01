/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpRowIdentity
public import NavierStokes.Unforced.FracCell.ModeGradSquare
public import NavierStokes.Unforced.FracCell.ModeVelSquare

/-!
# The angular modes of a field of second order are square integrable on a cell

## Motivation

The bound of one cell uses sums of squares of the angular modes of the velocity and of its
gradient, integrated over the rectangle with the weight of the cell. Are the modes measurable
and are these integrals finite? This module joins the two statements, for the gradient and
for the velocity, into one. It serves the analogue with fractional dissipation, in the bound
of one cell (question `unforced`).

## The idea

There is no new argument. A function on the half plane is called weighted square integrable
on a cell if it is measurable up to a null set on the rectangle and its squared modulus times
the line weight (`r` on the axis, `1` otherwise) is integrable there. One module proves this
for every component of every gradient mode, another for every component of every velocity
mode. This module states the conjunction.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.fieldModeSquare_holds`: the proposition
  `FieldModeSquareStatement`: for a cell box, a field of second order and every mode `n`, all
  components of the gradient mode and of the velocity mode are weighted square integrable on
  the cell.

## Relations

The proposition `Breakdown.CellCert.CellAnalysis.FieldModeSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpRowIdentity`. The two parts are
`Breakdown.CellCert.CellAnalysis.modeGradSquare`
(`NavierStokes.Unforced.FracCell.ModeGradSquare`) and
`Breakdown.CellCert.CellAnalysis.modeVelSquare`
(`NavierStokes.Unforced.FracCell.ModeVelSquare`). The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.RowCircleSeries` and
`NavierStokes.Unforced.FracCell.SharpEnergyModeSum`.

## What stays open

Nothing: the proposition is proved as stated.
-/

@[expose] public section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

theorem fieldModeSquare_holds : FieldModeSquareStatement := fun K hK m v G H hs n =>
  ⟨fun i q => modeGradSquare K hK m v G H hs n i q, fun i => modeVelSquare K hK m v G H hs n i⟩

end CellAnalysis

end CellCert

end Breakdown
