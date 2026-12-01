/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellLayerStatements
public import NavierStokes.Unforced.Cert.ExtendedMain
public import NavierStokes.Unforced.Weak.Main
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.CellReduction.AdjointStatements
public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CellReduction.PotentialShape
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The two pieces of the difference between the profile and the model of a cell system

The profile `W_q` of a cell system differs from its given field `W` by `(W_0 - W) + (W_q - W_0)`: a
piece that does not depend on `q`, and the motion of the profile in the box of parameters.
`Breakdown.CellLayerSystem.shiftPiecesOfSystem` packs the two pieces, their gradients and four
numbers as the `ShiftPieces` that the bridges of `gap_transfer` and `form_shift` take. The numbers
are those of `ShiftNumbers`, and nothing is proved here.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose` uses both definitions.

## Motivation

The clauses `gap_transfer` and `form_shift` of an extended certificate compare the profile of
the certificate with a model profile. In a cell system the model is the given field of the
cell layer, and the profile is defined by shape data. This module defines the decomposition of
the difference into two pieces, in the form that the two bridges take. It serves the cell
chain, in the step from a cell system to an extended certificate (question `unforced`).

## The idea

Let `W_q = P.field q` be the profile at the parameter `q`, and `W` the given field. Then
`W_q - W = (W_0 - W) + (W_q - W_0)`. The first piece does not depend on `q`; the second is the
motion of the profile inside the box of parameters. A cell system bounds the first piece in
sup norm by `centreSup` and its gradient in `L²` on each time slice by `centreGrad`, and the
second piece in sup norm by `boxSup` and its gradient in `L³` by `boxGrad`. The flag
`cubicForm` records which of the two norms of the gradient is used.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellLayerSystem.shiftPieceFields`: for a profile shape entry `P`
  and a field `W`, the two fields `P.field 0 - W` and `P.field q - P.field 0`.
* **definition** `Breakdown.CellLayerSystem.shiftPiecesOfSystem`: the `ShiftPieces` with these
  two pieces, their gradients, the flags `false` and `true`, and the numbers
  `(centreSup, boxSup)` and `(centreGrad, boxGrad)` of the `ShiftNumbers` `N`.

## Relations

The module uses `Breakdown.CellReduction.Instantiation.ProfileShapeEntry`,
`Breakdown.CertReduction.ShiftPieces` and `Breakdown.CellLayerSystem.ShiftNumbers`. It also
gathers the imports of the statement modules of the folder and of
`NavierStokes.Unforced.Cert.ExtendedMain` and `NavierStokes.Unforced.Weak.Main`.
`Breakdown.CellLayerSystem.shiftValid_of_parts` and
`Breakdown.CellLayerSystem.isExtendedCertificate_of_parts` use the pieces with the given field
`D.given` of the cell layer.

## What stays open

Nothing is proved here. That the two pieces satisfy the four bounds is the condition
`shift_numbers` of a cell system.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Breakdown.CertCell Breakdown.CertCell.GivenShape

noncomputable section

namespace Breakdown

namespace CellLayerSystem

/-- For a profile shape entry `P` and a field `W`, the two fields `P.field 0 - W` and
`P.field q - P.field 0`. -/
def shiftPieceFields {k : ℕ} (P : CellReduction.Instantiation.ProfileShapeEntry k) (W : ℝ → Space → Space) :
    Fin 2 → (Fin k → ℝ) → ℝ → Space → Space :=
  ![fun _ σ y => P.field 0 σ y - W σ y, fun q σ y => P.field q σ y - P.field 0 σ y]

/-- The `ShiftPieces` with the two pieces `P.field 0 - W` and `P.field q - P.field 0` of
`shiftPieceFields P W` and their gradients. The flags `cubicForm` are `false` and `true`, and the
numbers are `(centreSup, boxSup)` for the sup norms and `(centreGrad, boxGrad)` for the gradients,
from the `ShiftNumbers` `N`. -/
def shiftPiecesOfSystem {k : ℕ} (P : CellReduction.Instantiation.ProfileShapeEntry k) (W : ℝ → Space → Space)
    (N : ShiftNumbers) : CertReduction.ShiftPieces k where
  count := 2
  piece := shiftPieceFields P W
  pieceGrad := fun a q σ y => fderiv ℝ (shiftPieceFields P W a q σ) y
  cubicForm := ![false, true]
  supNum := ![N.centreSup, N.boxSup]
  gradNum := ![N.centreGrad, N.boxGrad]

end CellLayerSystem

end Breakdown
