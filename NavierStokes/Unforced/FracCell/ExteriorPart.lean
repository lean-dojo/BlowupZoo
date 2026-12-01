/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StExterior

/-!
# The exterior part of a cell split is nonnegative

## Motivation

A cell split writes the quadratic form as a sum over the cells plus an exterior part, the
integral of the density over the complement of the union of the cells. The clause of the
cell split asks this part to be nonnegative. This module derives it from the statement for
the complement of the cell region. It serves the analogue with fractional dissipation, in
the step from the cells to the cell certificate (question `unforced`).

## The idea

There is no analysis here. If the union of the cells of the split is the cell region, the
exterior part of the split is the integral of the local density over the complement of the
cell region, and the statement on that integral applies.

## Main results

* **all** `Breakdown.CellCert.Exterior.exteriorPartNonneg_of`: the proposition
  `ExteriorNonnegStatement` implies `ExteriorPartNonnegStatement`: for `1 < α < 5/4`, form
  data, exterior data, a cell split whose cells cover exactly the cell region, and an
  admissible field, the exterior part of the split is nonnegative.

## Relations

Both propositions are defined in `NavierStokes.Unforced.FracCell.StExterior`, the exterior
part in `NavierStokes.Unforced.FracCell.AssemblyDefs`. The hypothesis is proved by
`Breakdown.CellCert.Exterior.exteriorNonneg_of`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the result for the clause `exterior_bound` of the cell split.

## What stays open

The theorem has one proposition as a hypothesis, proved in the module before it.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

theorem exteriorPartNonneg_of (h1 : ExteriorNonnegStatement) : ExteriorPartNonnegStatement := by
  intro α hα1 hα2 k N c hc e he S hcover x hx
  unfold CellSplit.exteriorPart
  rw [hcover]
  exact h1 α hα1 hα2 c hc e he x hx

end Exterior

end CellCert

end Breakdown
