/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpRowIdentity
public import NavierStokes.Unforced.FracCell.AngularMode
public import NavierStokes.Unforced.FracCell.CircleWeak

/-!
# The angular derivative of a mode on a cell

## Motivation

For an angular mode that a cell does not resolve, the cell form uses the relation between the
velocity mode and the gradient mode in the angular direction. This module states that
relation at almost every point of the rectangle of a cell (`ModeTurnStatement`). It serves
the analogue with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

In cylindrical coordinates the derivative in the angle of the mode `n` of a vector field is
multiplication by `i n m` plus the turn of the frame: the radial and the angular component
exchange. So `r` times the gradient mode with second index `1` is `turnVec (n m)` applied to
the velocity mode. The identity holds at almost every point with `r > 0`; the rectangle of a
cell meets the axis in a set of measure zero.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.modeTurn_holds`: `ModeTurnStatement` holds: for a
  field of second order, a cell box and every `n`, at almost every point `p` of the rectangle,
  `turnVec (azimuth m n) (modeVec m n v p.1 p.2)` is the vector with the components
  `r gradMode m n G a 1 p`.

The one private lemma says that `r > 0` at almost every point of the rectangle.

## Relations

`Breakdown.CellCert.CellAnalysis.ModeTurnStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpRowIdentity`. The proof applies
`Breakdown.CellCert.CellFormula.angularMode` of `NavierStokes.Unforced.FracCell.AngularMode` to
`Breakdown.CellCert.CellEnergy.circleWeak` of `NavierStokes.Unforced.FracCell.CircleWeak`. The
result is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly

theorem modeTurn_holds : ModeTurnStatement := by
  intro m v G H hs K hK n
  filter_upwards [ae_restrict_of_ae
      (CellFormula.angularMode CellEnergy.circleWeak m v G H hs n),
    ae_rect_pos K hK] with p hp hpos
  obtain ⟨h0, h1, h2⟩ := hp hpos
  funext a
  fin_cases a <;> simp [turnVec, h0, h1, h2]

end Breakdown.CellCert.CellAnalysis
