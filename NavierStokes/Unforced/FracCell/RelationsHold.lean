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
# The ten families of linear relations among the true data, joined

## Motivation

The true data of an admissible tuple in a cell layout satisfy linear relations, indexed by a
sum of ten index types. Ten modules prove one family each. This module joins them into the
single statement that the cell calculus uses. It serves the analogue with fractional
dissipation, in the bound for one cell of the fractional cell system (question `unforced`).

## The idea

The index type `RelIndex` of a layout is a sum of ten types: radial coefficients, height
coefficients, turn, trace, zero mode, radial sides, height sides, axis, stream and side split.
`RelationsHoldStatement` says that every row `relationRow ρ`, paired with the true data of an
admissible tuple, gives zero. The proof is a case distinction on the summand of `ρ`; each case
is one of the ten hypotheses.

## Main results

* **all** `Breakdown.CellCert.CellFormula.relationsHold_of`: if the ten statements
  `RelRadialCoefStatement`, `RelHeightCoefStatement`, `RelTurnStatement`, `RelTraceStatement`,
  `RelZeroModeStatement`, `RelRadialSideStatement`, `RelHeightSideStatement`,
  `RelAxisStatement`, `RelStreamStatement` and `RelSideSplitStatement` hold, then
  `RelationsHoldStatement` holds: for every cell layout, every admissible tuple `x` and every
  relation index `ρ`, `∑_d relationRow ρ d · trueData x d = 0`.

This is the only declaration of the module.

## Relations

The ten hypotheses are defined in `NavierStokes.Unforced.FracCell.StCoordsProof` and the
conclusion `Breakdown.CellCert.CellFormula.RelationsHoldStatement` in
`NavierStokes.Unforced.FracCell.FormulaDataDefs`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, which supplies the ten hypotheses from
modules such as `NavierStokes.Unforced.FracCell.RelRadialCoef`,
`NavierStokes.Unforced.FracCell.RelTrace` and `NavierStokes.Unforced.FracCell.RelStream`.

## What stays open

The ten families are hypotheses here; other modules prove them.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

theorem relationsHold_of (h1 : RelRadialCoefStatement) (h2 : RelHeightCoefStatement) (h3 : RelTurnStatement)
    (h4 : RelTraceStatement) (h5 : RelZeroModeStatement) (h6 : RelRadialSideStatement)
    (h7 : RelHeightSideStatement) (h8 : RelAxisStatement) (h9 : RelStreamStatement)
    (h10 : RelSideSplitStatement) : RelationsHoldStatement := by
  intro k N c K S B L hL x hx ρ
  rcases ρ with ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ
  · exact h1 c K S B L hL x hx ρ
  · exact h2 c K S B L hL x hx ρ
  · exact h3 c K S B L hL x hx ρ
  · exact h4 c K S B L hL x hx ρ
  · exact h5 c K S B L hL x hx ρ
  · exact h6 c K S B L hL x hx ρ
  · exact h7 c K S B L hL x hx ρ
  · exact h8 c K S B L hL x hx ρ
  · exact h9 c K S B L hL x hx ρ
  · exact h10 c K S B L hL x hx ρ

end Breakdown.CellCert.CellFormula
