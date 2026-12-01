/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCoordsProof

/-!
# The parametrization of the cell data returns the data of an admissible field

## Motivation

The data of a field on a cell satisfy linear relations, so some of them are determined by
the others. The bound for one cell works with a parametrization: a map `param` that
rebuilds all the data from the free ones. This is legitimate only if `param` returns the
data of an admissible field unchanged. This module proves that. It serves the analogue with
fractional dissipation, in the bound for one cell (question `unforced`).

## The idea

A parametrization `P` selects some relations, the rows of the matrix `P.relation`, and for
each of them one datum that the relation is solved for. `P.param w` keeps the free part of
`w` and fills in the solved data by inverting the square block of the relations. If a
vector `u` satisfies the selected relations, then `P.param u = u`
(`ParamRecoverStatement`). The data `L.trueData x` of an admissible field satisfy every
relation of the layout (`RelationsHoldStatement`), and the rows of `P.relation` are rows of
the layout. The theorem composes the two facts.

## Main results

* **all** `Breakdown.CellCert.CellFormula.trueParam_of`: if `RelationsHoldStatement` and
  `ParamRecoverStatement` hold, then `TrueParamStatement` holds: for every valid cell layout
  `L`, every parametrization `P` with `IsCellParam L P sel` and every admissible tuple `x`,
  `P.param (L.trueData x) = L.trueData x`.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StCoordsProof`. The statements are
defined in `NavierStokes.Unforced.FracCell.FormulaDataDefs`
(`Breakdown.CellCert.CellFormula.RelationsHoldStatement`,
`Breakdown.CellCert.CellFormula.TrueParamStatement`) and in
`NavierStokes.Unforced.FracCell.ParamDefs`
(`Breakdown.CellCert.CellFormula.ParamRecoverStatement`). The theorem is used by
`Breakdown.CellCert.CellFormula.shiftedParam_of_relations` in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, with
`Breakdown.CellCert.CellFormula.paramRecover` of
`NavierStokes.Unforced.FracCell.ParamRecover` for the second hypothesis. The relations are
collected by `Breakdown.CellCert.CellFormula.relationsHold_of` in
`NavierStokes.Unforced.FracCell.RelationsHold`.

## What stays open

Nothing in this step: the theorem is an implication between three statements, and its two
hypotheses are proved in other modules.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

theorem trueParam_of (h1 : RelationsHoldStatement) (h2 : ParamRecoverStatement) : TrueParamStatement := by
  intro k N c K S B L hL P sel hP x hx
  refine h2 P hP.param (L.trueData x) ?_
  funext i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, hP.rows i]
  exact h1 c K S B L hL x hx (sel i)

end Breakdown.CellCert.CellFormula
