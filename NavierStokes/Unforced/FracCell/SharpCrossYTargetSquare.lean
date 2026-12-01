/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYSharpCross
public import NavierStokes.Unforced.FracCell.SharpTargetSquare

/-!
# The target fields of a cell are square integrable: the folded target

## Motivation

The sharp bound of a cell uses the folded strain target and the velocity target of each mode.
Their square integrability on the rectangle of the cell is part of a larger statement proved
elsewhere. This module extracts the two parts that the cross terms need. It serves the
analogue with fractional dissipation, in the bound for one cell of the fractional cell system
(question `unforced`).

## The idea

`SharpTargetSquareStatement` has four parts: the folded strain target, the velocity target,
the folded row couplings and the velocity row couplings are measurable with integrable
weighted squares. `YTargetSquareStatement` is the conjunction of the first two. The proof
takes them from the theorem that proves the larger statement.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.yTargetSquare_holds`: `YTargetSquareStatement`
  holds. For `1 < α < 5/4`, form data, cell data with an axisymmetric weight, an admissible
  tuple and reals `ζ`: for `n` in `yModes` each entry of `yFolded` is measurable on the
  rectangle with integrable weighted square, and for a resolved `n` so is each component of
  `yVelocity`.

This is the only declaration of the module.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.YTargetSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpYSharpCross`. The proof uses the theorem `sharpTargetSquare`
of `NavierStokes.Unforced.FracCell.SharpTargetSquare`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

Nothing: the statement is a part of one that is proved in full.
-/

@[expose] public section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

theorem yTargetSquare_holds : YTargetSquareStatement := by
  intro α h1 h2 k N c hform K S B Cl slots R hcell hax x hx ζ
  obtain ⟨hF, hV, -, -⟩ := sharpTargetSquare α h1 h2 c hform K S B Cl R hcell hax x hx ζ
  exact ⟨fun n hn i q => hF n hn i q, fun n hn i => hV n hn i⟩

end CellAnalysis

end CellCert

end Breakdown
