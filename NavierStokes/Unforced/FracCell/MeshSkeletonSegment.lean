/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The standard face segment of a skeleton key

A skeleton key names a segment by its level, its ends and its test coefficients, but a moment needs
a strip, so a second level. `Breakdown.CellCert.CellCoordinates.MeshSkeletonInternal.keySegment`
fixes one: `keySegment rad lev lo hi t` is the `FaceSegment` with these data and `other = lev + 1`.
`NavierStokes.Unforced.FracCell.MeshSkeletonPair` and `NavierStokes.Unforced.CertCell.StatementDefs`
use it.

## Motivation

A skeleton key names a segment by its level, its ends and its test coefficients, but a moment
needs a strip, so a second level. This module fixes one: the level plus one. It serves the
analogue with fractional dissipation (question `unforced`), and the cell layer of the
unforced chain reaches it too.

## The idea

`keySegment rad lev lo hi t` is the `FaceSegment` with the given orientation, level, ends and
test coefficients, and with `other = lev + 1`. Moments do not depend on the strip, so this
choice does not matter; it only makes the value of a key a definite expression.

## Main results

The module has one definition and no theorem.

* **definition** `Breakdown.CellCert.CellCoordinates.MeshSkeletonInternal.keySegment`: the face
  segment `⟨rad, lev, lev + 1, lo, hi, t⟩`.

## Relations

`Breakdown.CellCert.CellFormula.FaceSegment` is defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. The definition is used by
`NavierStokes.Unforced.FracCell.MeshSkeletonPair`,
`NavierStokes.Unforced.FracCell.MeshSkeletonSplit`,
`NavierStokes.Unforced.CertCell.StatementDefs` and further modules of `CertCell`.

## What stays open

Nothing: the module is a definition.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

namespace MeshSkeletonInternal

/-- The face segment `⟨rad, lev, lev + 1, lo, hi, t⟩`. It is radial when `rad` is true, its level is
`lev`, its opposite level `lev + 1`, its range `lo` to `hi`, and its test coefficients are `t`. -/
def keySegment (rad : Bool) (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ) : FaceSegment := ⟨rad, lev, lev + 1, lo, hi, t⟩

end MeshSkeletonInternal

end Breakdown.CellCert.CellCoordinates

end
