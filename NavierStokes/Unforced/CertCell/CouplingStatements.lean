/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements of linear algebra for the coupling of the cells

Between the quadratic forms of the analysis and those of the finite problem stand two inequalities
of linear algebra, stated here as propositions. `Breakdown.CertCell.Coupling.InverseFormCreditHolds`
says: for a positive definite real matrix `G`, a complex vector `t` and `A ≥ 0`, if
`‖c* t‖² ≤ A · realQuadForm G c` for all `c`, then `realQuadForm G⁻¹ t ≤ A`.
`Breakdown.CertCell.Coupling.GlobalLeafHolds` is, up to terms that stand on both sides, the
inequality `Σ (2 ζᵢ hᵢ − ζᵢ²/tw) ≤ tw Σ hᵢ²` for `tw > 0`.
`NavierStokes.Unforced.CertCell.CouplingInverseCredit` and
`NavierStokes.Unforced.CertCell.CouplingGlobalLeaf` prove them.

## Motivation

The assembly of the cell layer joins the quadratic forms of the cells and of the patches.
Between the forms of analysis and the forms of the finite problem stand a few inequalities
of linear algebra. This module states them as propositions. It serves the cell layer, which
derives the coercive estimate of an extended certificate from a cell system (question
`unforced`).

## The idea

Three notions of a form of a complex vector are used: `quadForm A x = Re(x* A x)`, its version
`realQuadForm` for a real matrix, and the cross term `crossForm A x u = Re(x* A u)`. The first
proposition is the duality between a positive definite form `G` and its inverse: a bound of
all pairings `|c* t|² ≤ A · G(c)` gives `t* G⁻¹ t ≤ A`. The second is the inequality
`2ab − a²/t ≤ t b²` summed over the pins, which lets the pin pairings be replaced by free
variables.

## Main results

The module has only definitions. The main ones:

* **definition** `Breakdown.CertCell.Coupling.InverseFormCreditHolds`: for a positive definite
  real matrix `G`, a complex vector `t` and `A ≥ 0`: if `‖c* t‖² ≤ A · realQuadForm G c` for all
  `c`, then `realQuadForm G⁻¹ t ≤ A`.
* **definition** `Breakdown.CertCell.Coupling.GlobalLeafHolds`: for `tw > 0` and real vectors
  `ℓ`, `h`, `κ`, `ζ`:
  `Σ (κᵢ ℓᵢ + 2 ζᵢ hᵢ) − Σ ζᵢ²/tw − cw Σ κᵢ² ≤ Σ κᵢ ℓᵢ + tw Σ hᵢ² − cw Σ κᵢ²`.
* **definition** `Breakdown.CertCell.Coupling.crossForm`: `Re(x* A u)`.

The module has 12 further definitions: auxiliary forms and propositions on sources, ports,
row splits and factors of an inverse form. They are not listed.

## Relations

`Breakdown.CertCell.Coupling.quadForm`, `Breakdown.CertCell.Coupling.realQuadForm` and
`Breakdown.CertCell.Coupling.inverseWeightedSq` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`.
`NavierStokes.Unforced.CertCell.CouplingInverseCredit` proves `InverseFormCreditHolds`, and
`NavierStokes.Unforced.CertCell.CouplingGlobalLeaf` proves `GlobalLeafHolds`.
`NavierStokes.Unforced.CertCell.BridgeStatements` and
`NavierStokes.Unforced.CertCell.CellCalculusStatements` import this module.

## What stays open

Nothing is proved here: the module states propositions of linear algebra for all matrices
and vectors.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Coupling

/-- The cross term `Re(x* A u)` of a complex matrix `A` at two complex vectors `x`, `u`. -/
def crossForm {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x u : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ u)).re

def signDiag {d : ℕ} (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun a => (s a : ℂ))

/-- The proposition that a bound of all pairings with a vector by a positive definite form bounds
the inverse form at that vector. That is, for a positive definite real matrix `G`, a complex vector
`t` and `A ≥ 0`, if `‖c* t‖² ≤ A · realQuadForm G c` for all `c`, then `realQuadForm G⁻¹ t ≤ A`. -/
def InverseFormCreditHolds : Prop :=
  ∀ {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (t : Fin N → ℂ) (A : ℝ),
    G.PosDef → 0 ≤ A → (∀ c : Fin N → ℂ, ‖star c ⬝ᵥ t‖ ^ 2 ≤ A * realQuadForm G c) →
    realQuadForm G⁻¹ t ≤ A

/-- The proposition that `Σ (2 ζᵢ hᵢ − ζᵢ²/tw) ≤ tw Σ hᵢ²` for `tw > 0`, in the form with terms that
stand on both sides. That is, for real vectors `ℓ`, `h`, `κ`, `ζ` and a real `cw`,
`Σ (κᵢ ℓᵢ + 2 ζᵢ hᵢ) − Σ ζᵢ²/tw − cw Σ κᵢ²` is at most `Σ κᵢ ℓᵢ + tw Σ hᵢ² − cw Σ κᵢ²`. -/
def GlobalLeafHolds : Prop :=
  ∀ {k : ℕ} (tw cw : ℝ) (ℓ h κ ζ : Fin k → ℝ), 0 < tw →
    ∑ i, (κ i * ℓ i + 2 * ζ i * h i) - ∑ i, ζ i ^ 2 / tw - cw * ∑ i, κ i ^ 2
      ≤ ∑ i, κ i * ℓ i + tw * ∑ i, h i ^ 2 - cw * ∑ i, κ i ^ 2

end Coupling

end CertCell

end Breakdown
