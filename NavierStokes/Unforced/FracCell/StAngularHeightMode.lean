/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StAngularMode

/-!
# Statement: the angular derivative of the axial derivative of an angular mode

## Motivation

The cell calculus needs, for each angular mode of a field, the second derivative in the
angular and axial directions in terms of first derivatives. This module states that relation
as a proposition, to be proved in a separate module. It serves the analogue with fractional
dissipation, in the bound of one cell (question `unforced`); the cell layer of the unforced
equations uses it too.

## The idea

Let `(v, G, H)` be a field of second order with symmetry of order `m`, and let `k = n m` be
the frequency of the mode `n`. In the moving frame (radial `0`, angular `1`, axial `2`) the
mode of the second derivative in the directions `(θ, z)` is, up to the factor `r`, the angular
derivative of the axial column of the gradient mode. The derivative of the frame adds a
rotation of the first two components:
`r · Hₙ(0, θ, z) = i k Gₙ(0, z) - Gₙ(1, z)`, `r · Hₙ(1, θ, z) = i k Gₙ(1, z) + Gₙ(0, z)`,
`r · Hₙ(2, θ, z) = i k Gₙ(2, z)`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CellFormula.AngularHeightModeStatement`: for every field
  of second order and every `n`, the three identities above hold at almost every point
  `(r, z)` of the plane with `r > 0`.

## Relations

The statement uses the modes `modeThird` and `gradMode` of
`NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.AngularHeightMode` proves it from the weak derivative on
circles; `NavierStokes.Unforced.FracCell.StrainFaceHeightTurn` uses it. It is the analogue, one
derivative higher, of `Breakdown.CellCert.CellFormula.AngularModeStatement`.

## What stays open

The module states the proposition and does not prove it.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def AngularHeightModeStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * modeThird m n H 0 1 2 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 0 2 p - gradMode m n G 1 2 p ∧
      (p.1 : ℂ) * modeThird m n H 1 1 2 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 1 2 p + gradMode m n G 0 2 p ∧
      (p.1 : ℂ) * modeThird m n H 2 1 2 p = ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 2 2 p

end CellFormula

end CellCert

end Breakdown
