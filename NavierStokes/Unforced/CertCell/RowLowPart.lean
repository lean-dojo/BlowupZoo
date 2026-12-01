/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowLowPartCore
public import NavierStokes.Unforced.CertCell.RowLowPartBasis
public import NavierStokes.Unforced.CertCell.LabelRowProfileSsp
public import NavierStokes.Unforced.CertCell.LabelRowProfilePressure

/-!
# The row moment of a cell without the profile terms is linear in the harmonic data

A row of the cell layer pairs the linearized equation with a polynomial solenoidal test field on one
cell, and the part of this pairing without the profile is a fixed linear functional of the data of
the cell. `Breakdown.CertCell.CellCalculus.rowLowPart_holds` derives this, `RowLowPartStatement`,
from `HarmonicLiftStatement`, `HarmonicPressureLiftStatement` and `HarmonicSideDataStatement`. In
symbols, `rowVolume - rowBoundaryGrad + rowBoundaryPres` is the sum over the data `d` of
`ownRowVector` times `harmonicData`. `NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses
the theorem.

## Motivation

A row of the cell layer pairs the linearized equation with a polynomial solenoidal test
field `φ` on one cell. The part of this pairing that does not involve the profile consists
of a volume term, the boundary terms of the Laplacian and the boundary terms of the
pressure. For the finite problem this part must be a fixed linear functional of the data of
the cell. This module states the result with all auxiliary statements discharged. It serves
the row expansion of the cell layer (question `unforced`).

## The idea

The work is in the modules that this one imports. The core theorem proves the identity for
the row profile made of the modes of `(v, G, H)` and of the pressure gradient, block by
block: coefficients of the gradient, coefficients of the velocity, moments of the gradient
on the sides, moments of the pressure on the sides. Two expansion lemmas for polynomials
and two integration by parts identities for that row profile are hypotheses of the core.
Here they are supplied by the modules that prove them.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.rowLowPart_holds`: the proposition
  `RowLowPartStatement` follows from `HarmonicLiftStatement`, `HarmonicPressureLiftStatement`
  and `HarmonicSideDataStatement`. For a harmonic layout `L` of a cell `K` with the single
  mode `ι.1`, a periodic field of second order `(v, G, H)`, a periodic pressure gradient `Pg`,
  a row profile `R` that agrees almost everywhere on the cell with the modes of `v`, `G`, the
  Laplacian and `Pg`, and a test field `φ` that is solenoidal, regular at the axis and of the
  shape of degree `L.degSide`, with `L.degSide + 2 ≤ L.degCoef` and a pressure segmentation:
  `rowVolume - rowBoundaryGrad + rowBoundaryPres` for `R` and `φ` equals
  `∑ d, ownRowVector L k ω φ d · harmonicData L (labelTime ι) v G H Pg d`, with `k` the
  azimuthal number and `ω` the time frequency of the label.

This is the only declaration of the module.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements`. The proof
is `Breakdown.CertCell.CellCalculus.rowLowPart_of_parts` of
`NavierStokes.Unforced.CertCell.RowLowPartCore`, applied to
`Breakdown.CertCell.CellCalculus.segmentTestExpansion`,
`Breakdown.CertCell.CellCalculus.cellBasisExpansion` and the integration by parts identities
of `NavierStokes.Unforced.CertCell.LabelRowProfileSsp` and
`NavierStokes.Unforced.CertCell.LabelRowProfilePressure`.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses the result.

## What stays open

The three hypotheses are statements about the time harmonics of a periodic field, of its
pressure and of the side data; other modules of the folder prove them. The convection by
the profile is not part of this identity.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

/-- The row moment of a cell without the profile terms is linear in the harmonic data of the cell.
This is `RowLowPartStatement`, and the theorem derives it from `HarmonicLiftStatement`,
`HarmonicPressureLiftStatement` and `HarmonicSideDataStatement`. The proof is `rowLowPart_of_parts`
applied to `segmentTestExpansion`, `cellBasisExpansion`, the three hypotheses and the integration by
parts identities `labelRowProfile_sumSecondPartials` and `labelRowProfile_pressure`. -/
theorem rowLowPart_holds (h1 : HarmonicLiftStatement) (h2 : HarmonicPressureLiftStatement)
    (h3 : HarmonicSideDataStatement) : RowLowPartStatement :=
  rowLowPart_of_parts segmentTestExpansion cellBasisExpansion h1 h2 h3
    (fun K hK m v G H Pg hv ι hax φ hφ => labelRowProfile_sumSecondPartials h1 K hK m v G H Pg hv ι hax φ hφ)
    (fun K hK m v G H Pg hp ι hax φ hs hφ => labelRowProfile_pressure h2 K hK m v G H Pg hp ι hax φ hs hφ)

end CellCalculus

end CertCell

end Breakdown
