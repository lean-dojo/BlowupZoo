/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.AssemblyDefs

/-!
# Statements: the quadratic form splits over the cells, and admissible fields are a linear space

## Motivation

The nonnegativity of the quadratic form of a cell certificate is reduced to finite matrices,
one for each cell, and a tree certificate. Two facts carry the reduction: the form dominates
the sum of the contributions of the cells, and the admissible fields form a linear space, so
that the form can be studied as a quadratic form in finitely many moments. This module states
both. It serves the analogue with fractional dissipation, in the step from a cell system to a
cell certificate (question `unforced`).

## The idea

A cell split `S` cuts the cell region into cells. For an admissible field `x` and a vector
`ζ`, `S.cellPart c α K x ζ` is the integral of the local density over the cell `K`, plus the
weighted squares of the row functionals of the rows of the cell, plus the pin terms. The
first statement says that the sum of the cell parts, the integral of the local density over
the complement of the cells and the value of the global diagonal matrix at the state of
`(x, ζ)` is at most `c.quadForm α` at `x`.

## Main results

The module has two definitions.

* **definition** `Breakdown.CellCert.Assembly.QuadFormSplitStatement`: for `1 < α < 5/4`, form
  data, a cell split with `S.IsCellSplit c α`, an admissible `x` and every `ζ`,
  `∑ cellPart K x ζ + exteriorPart x + quadValue (S.globalMatrix c) (S.stateOf x ζ)` is at
  most `c.quadForm α` at the components of `x`.
* **definition** `Breakdown.CellCert.Assembly.AdmissibleLinearStatement`: for every `c`, the
  zero tuple is admissible, and sums and real multiples of admissible tuples are admissible.

## Relations

The cell split, its parts and `IsAdmissible` are defined in
`NavierStokes.Unforced.FracCell.AssemblyDefs`.
`NavierStokes.Unforced.FracCell.QuadFormSplit` and
`NavierStokes.Unforced.FracCell.AdmissibleLinear` prove the statements;
`NavierStokes.Unforced.FracCell.FormNonneg` has them as hypotheses of
`Breakdown.CellCert.Assembly.formNonneg_of_tree_of`.

## What stays open

The module states the two propositions and does not prove them.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

def QuadFormSplitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ S : CellSplit k N, S.IsCellSplit c α →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      (∑ K, S.cellPart c α K x ζ) + S.exteriorPart c α x + quadValue (S.globalMatrix c) (S.stateOf x ζ)
        ≤ c.quadForm α x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def AdmissibleLinearStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N),
    IsAdmissible c 0 ∧ (∀ x x', IsAdmissible c x → IsAdmissible c x' → IsAdmissible c (x + x')) ∧
      ∀ (r : ℝ) x, IsAdmissible c x → IsAdmissible c (r • x)

end Assembly

end CellCert

end Breakdown
