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
# A function bounded below by a quadratic form of a state

## Motivation

The tree certificate proves that a function `Q` on a vector space is nonnegative from a
bound of `Q` by a finite quadratic form. In which sense does the finite form bound `Q` from
below? This module holds the definition. It serves the analogue with fractional dissipation,
in the step from the cells to the cell certificate; the cell layer of the unforced equations
also reaches it (question `unforced`).

## The idea

Let `z₀` send a point `x` to a vector of `a` moments, and let `u` be an auxiliary vector of
`b` real numbers. The state of `(x, u)` is the pair `(z₀(x) + L u, u)` for a fixed matrix
`L`. The function `Q` is bounded below by the form `Ψ` if `Ψ(state) ≤ Q(x)` for every `x`
and every `u`. The auxiliary vector may be chosen freely. In the application `x` is an
admissible field with its multipliers, `z₀(x)` the vector of its moments in the cell split,
`u` an auxiliary vector attached to the pins, and `Q` the quadratic form of the cell
certificate.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.Finite.IsStateBound`: for `Q : V → ℝ`, `z₀ : V → ℝᵃ`, a
  matrix `L` of size `a × b` and a square matrix `Ψ` indexed by the `a` moments and the `b`
  auxiliary variables: `quadValue Ψ (z₀ x + L u, u) ≤ Q x` for all `x` and `u`.

## Relations

`Breakdown.CellCert.Finite.quadValue` and the tree certificate are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. The definition is the hypothesis of
`Breakdown.CellCert.Finite.tree_final` (`NavierStokes.Unforced.FracCell.TreeFinal`). The
module is also imported by `NavierStokes.Unforced.FracCell.AssemblyDefs`,
`NavierStokes.Unforced.FracCell.CellSystemDefs` and
`NavierStokes.Unforced.CertCell.CertificateStatements`.

## What stays open

Nothing is proved here: the module has a definition only.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CellCert.Finite

def IsStateBound {V : Type*} {a b : ℕ} (Q : V → ℝ) (z₀ : V → Fin a → ℝ) (L : Matrix (Fin a) (Fin b) ℝ)
    (Ψ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) : Prop :=
  ∀ (x : V) (u : Fin b → ℝ), quadValue Ψ (Sum.elim (z₀ x + L *ᵥ u) u) ≤ Q x

namespace TreeCertificate

variable {a b : ℕ} (T : TreeCertificate a b)

end TreeCertificate

end Breakdown.CellCert.Finite
