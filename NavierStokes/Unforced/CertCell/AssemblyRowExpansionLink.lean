/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowParts

/-!
# The row moment expansion from its nine parts

The row moment expansion bounds, for each cell, the difference between the row moments of the right
side and their prediction from the cell state, and its proof is cut into nine statements. The main
result is `Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`: the nine propositions, from
`RowIdentityHolds` to `RowCombineHolds`, imply `RowMomentExpansionHolds`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies it to the proofs of the nine parts.

## Motivation

The row moment expansion bounds, for each cell, the difference between the row moments of the
right side and their prediction from the cell state. Its proof is cut into nine statements.
This module composes them. It serves the cell calculus of the chain from a cell system
(question `unforced`): the row stage of the assembly of the form of one cell.

## The idea

The nine parts are the row identity, the bounds of the frequency, error, long, deactivated
and actuator pieces, the split of the deactivated piece into group pieces, the allowance
split, and the combination of the pieces. Each part is a proposition about all cell layer
data. The module instantiates them at the given data and feeds the first eight into the
combination. The row identity gets the shape facts of the actuators and the mode class from
`AssemblyRegular`. The error bound gets the vanishing of the model outside its labels from
`PotentialConditions`. The allowance split gets `CellCalculusConditions` from
`RowFunctionalConditions`.

## Main results

* **all** `Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`: `RowIdentityHolds`,
  `FreqPieceBoundHolds`, `ErrorPieceBoundHolds`, `LongPieceBoundHolds`, `DeactSplitHolds`,
  `DeactPieceBoundHolds`, `ActuatorPieceBoundHolds`, `AllowanceSplitHolds` and
  `RowCombineHolds` imply `RowMomentExpansionHolds`.

This is the only declaration of the module.

## Relations

The nine propositions are stated in `NavierStokes.Unforced.CertCell.AssemblyRowParts`, and
`Breakdown.CertCell.Assembly.RowMomentExpansionHolds` in
`NavierStokes.Unforced.CertCell.AssemblyStatements`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies the theorem to the proofs of the nine
parts, among them `Breakdown.CertCell.Assembly.rowCombine`,
`Breakdown.CertCell.Assembly.actuatorPieceBound_holds`,
`Breakdown.CertCell.Assembly.allowanceSplit_holds` and
`Breakdown.CertCell.Assembly.deactSplit_holds`.

## What stays open

The nine parts are hypotheses here; other modules prove them. The conclusion keeps the
hypotheses `PotentialConditions`, `RowConditions` and `RowFunctionalConditions` on the
entries of a cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

/-- Nine propositions imply `RowMomentExpansionHolds`. They are `RowIdentityHolds`,
`FreqPieceBoundHolds`, `ErrorPieceBoundHolds`, `LongPieceBoundHolds`, `DeactSplitHolds`,
`DeactPieceBoundHolds`, `ActuatorPieceBoundHolds`, `AllowanceSplitHolds` and `RowCombineHolds`. The
row moment expansion bounds, for each cell, the difference between the row moments of the right side
and their prediction from the cell state. -/
theorem rowMomentExpansion_of_parts (hI : RowIdentityHolds) (hF : FreqPieceBoundHolds)
    (hE : ErrorPieceBoundHolds) (hL : LongPieceBoundHolds) (hS : DeactSplitHolds) (hD : DeactPieceBoundHolds)
    (hAct : ActuatorPieceBoundHolds) (hA : AllowanceSplitHolds) (hCmb : RowCombineHolds) :
    RowMomentExpansionHolds := by
  intro k C nE nM D R A P states hreg htf tauMax hT hstates hP hC hRF
  exact hCmb D R A P states hstates hC hRF
    (hI D R A P states hstates hreg htf tauMax hT hreg.field.actuators hreg.field.mode_class hP hC hRF)
    (hF D R A P states hstates hreg htf hC hRF)
    (hE D R A P states hstates hreg htf hP.velocity_off_labels hP.vorticity_off_labels hC hRF)
    (hL D R A P states hstates hreg htf hC hRF)
    (hS D R A P states hstates hreg htf hP hC hRF)
    (hD D R A P states hstates hreg htf hP hC hRF)
    (hAct D R A P states hstates hreg htf hC hRF)
    (hA D R A P states hstates hreg htf hRF.cell_conditions hP hC hRF)

end Assembly

end CertCell

end Breakdown
