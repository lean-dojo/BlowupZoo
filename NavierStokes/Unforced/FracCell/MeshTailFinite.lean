/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshTailModes
public import NavierStokes.Unforced.FracCell.MeshTailCoef
public import NavierStokes.Unforced.FracCell.MeshTailAngle

/-!
# The tail bound for finite sets of coefficients: composition

## Motivation

The tail majorant is first proved for finite sets of index pairs (`TailFiniteStatement`).
This module composes the two steps that give it. It serves the analogue with fractional
dissipation (question `unforced`), in the cell calculus.

## The idea

The coefficients of an output mode are angular Fourier coefficients of the coefficients of
the angle field (`CoefModeStatement`). The Bessel inequality in the angle bounds the sum over
the output modes by the average over the angle, and `AngleTailStatement` bounds that average
by the majorant. That argument is the theorem `tailFinite_of` of another module. This module
applies it to the proofs of the two statements.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.tailFinite_holds`: `TailFiniteStatement` holds: for a
  cell box with bases, `m ≥ 1`, a tail family with `IsTailRegular` and `IsTailBounds`, an array
  `w` and a finite set `F` of index pairs, the weighted sum over the outputs, the output modes
  and the pairs of `F` of degree above `D` of the squared coefficients of the output modes is
  at most `T.majorant w`.

## Relations

The theorem is `Breakdown.CellCert.CellAnalysis.MeshTail.tailFinite_of` applied to
`Breakdown.CellCert.CellAnalysis.coefMode_holds` and
`Breakdown.CellCert.CellAnalysis.angleTail_holds`. It is used by
`NavierStokes.Unforced.FracCell.MeshTail`.

## What stays open

Nothing: the statement is proved for every tail family with the two properties.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

theorem tailFinite_holds : TailFiniteStatement := MeshTail.tailFinite_of coefMode_holds angleTail_holds

end CellAnalysis

end CellCert

end Breakdown
