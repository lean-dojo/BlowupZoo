/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDataDefs

/-!
# Statements: the angular modes of a field have weak derivatives in the open half plane

## Motivation

The moments of an angular mode on the sides and at the corners of a cell are defined by
integrals over strips. That they do not depend on the strip follows from an integration by
parts in the half plane `(r, z)`, which needs the modes to have weak derivatives there. This
module states that, with an integrability fact near the axis. It serves the analogue with
fractional dissipation, in the bound of one cell (question `unforced`); the cell layer of the
unforced equations uses it too.

## The idea

Let `(v, G, H)` be a field of second order. In the moving frame (radial `0`, angular `1`,
axial `2`), the columns `Gₙ(a, 0)` and `Gₙ(a, 2)` of the gradient mode should be the
derivatives in `r` and in `z` of the velocity mode `vₙ(a)`, and the mixed mode `Hₙ(a, 0, 2)`
the derivative in `r` of `Gₙ(a, 2)` and in `z` of `Gₙ(a, 0)`. The statement says this in the
weak sense, against smooth test functions `ψ(r, z)` with compact support in `r > 0`:
`∫ ∂ᵣψ · vₙ(a) = -∫ ψ · Gₙ(a, 0)`, and the three analogous identities.

## Main results

The module has two definitions.

* **definition** `Breakdown.CellCert.CellFormula.ModeWeakIdentityStatement`: for every field
  of second order, every `n`, every component `a` and every smooth `ψ` on the plane with
  compact support in `r > 0`, the four identities above hold.
* **definition** `Breakdown.CellCert.CellFormula.ModeHeightAxisStatement`: for every field of
  second order and all `n`, `a`, `R`, `Z`, the function `gradMode n a 2` is integrable on
  `[0, R] × [-Z, Z]`.

## Relations

The modes are defined in `NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.ModeWeakIdentity` and
`NavierStokes.Unforced.FracCell.ModeHeightAxis` prove the two statements;
`NavierStokes.Unforced.FracCell.CornerIndependenceParts` uses them for the independence of the
corner moments.

## What stays open

The module states the two propositions and does not prove them.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

def ModeHeightAxisStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ (n : ℤ) (a : Fin 3) (R Z : ℝ), IntegrableOn (gradMode m n G a 2) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z)

def ModeWeakIdentityStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ (n : ℤ) (a : Fin 3) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a = -∫ p, (ψ p : ℂ) * gradMode m n G a 0 p) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a = -∫ p, (ψ p : ℂ) * gradMode m n G a 2 p) ∧
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * gradMode m n G a 2 p =
        -∫ p, (ψ p : ℂ) * modeThird m n H a 0 2 p) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a 0 p =
        -∫ p, (ψ p : ℂ) * modeThird m n H a 0 2 p)

end Breakdown.CellCert.CellFormula
