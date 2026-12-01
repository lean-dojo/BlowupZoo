/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Statement: a vector that satisfies the relations is recovered from its free coordinates

## Motivation

The form of a cell is computed from finitely many data of a field, and these data satisfy
linear relations. The formula uses the relations to eliminate one coordinate per relation. This
module states that the elimination loses nothing: a vector that satisfies the relations is
equal to its parametrization by the free coordinates. It serves the analogue with fractional
dissipation, in the formula for the form of one cell (question `unforced`). The module is also
in the import closure of the cell layer of the unforced equations.

## The idea

A `ParamData D` consists of a complex matrix `relation`, with one row per relation and one
column per coordinate `d : D`, of a choice `solved` of one coordinate for each relation, and of
a set `skeleton` of coordinates. The square block of `relation` on the solved columns is
`solvedBlock`. The free part of a vector `w` is `w` with the solved coordinates set to zero, and
`param w` is the free part minus the vector that has `solvedBlock⁻¹ (relation · freePart w)` on
the solved coordinates. `IsParamData P` says that `solved` is injective, that no solved
coordinate is in `skeleton`, and that the determinant of `solvedBlock` is invertible. The
statement says that `param u = u` for every `u` in the kernel of `relation`.

## Main results

The module has one definition, a proposition, and no theorem.

* **definition** `Breakdown.CellCert.CellFormula.ParamRecoverStatement`: for every finite type
  `D`, every `P : ParamData D` with `IsParamData P` and every `u : D → ℂ` with
  `P.relation *ᵥ u = 0`, `P.param u = u`.

## Relations

Uses `Breakdown.CellCert.CellFormula.ParamData`,
`Breakdown.CellCert.CellFormula.ParamData.param` and
`Breakdown.CellCert.CellFormula.IsParamData` of `NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.ParamRecover` proves the statement. It is used in
`NavierStokes.Unforced.FracCell.TrueParam`, `NavierStokes.Unforced.FracCell.ShiftedParam` and
`NavierStokes.Unforced.CertCell.CellCalculusStatements`.

## What stays open

Nothing is proved here: the module only states the proposition.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

namespace ParamData

variable {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)

end ParamData

def ParamRecoverStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D), IsParamData P →
    ∀ u : D → ℂ, P.relation *ᵥ u = 0 → P.param u = u

end Breakdown.CellCert.CellFormula
