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
# Statements: integrability of the angular modes and the angular derivative of a mode

## Motivation

The cell calculus works with the angular modes of the velocity and of its gradient on the
rectangle of a cell. Two basic facts are used in many places: the modes are integrable with
the line weight, and the angular column of the gradient mode is determined by the velocity
mode. This module states both as propositions. It serves the analogue with fractional
dissipation, in the bound of one cell (question `unforced`); the cell layer of the unforced
equations uses them too.

## The idea

Let `(v, G, H)` be a field of second order with symmetry of order `m`, and `k = n m` the
frequency of the mode `n`. In the moving frame (radial `0`, angular `1`, axial `2`), the
gradient in the angular direction is `r⁻¹` times the derivative in the angle. For the Fourier
coefficients this gives, with the rotation of the frame,
`r · Gₙ(0, θ) = i k vₙ(0) - vₙ(1)`, `r · Gₙ(1, θ) = i k vₙ(1) + vₙ(0)`,
`r · Gₙ(2, θ) = i k vₙ(2)`. The right side is `turnVec k vₙ`.

## Main results

The module has two definitions.

* **definition** `Breakdown.CellCert.CellFormula.ModeIntegrableStatement`: for every field of
  second order, every cell box `K`, every `n` and every component `a`, the functions
  `lineWeight(r) · modeVec n a` and `lineWeight(r) · gradMode n a b`, for all `b`, are
  integrable on `K.rect`.
* **definition** `Breakdown.CellCert.CellFormula.AngularModeStatement`: for every field of
  second order and every `n`, the three identities above hold at almost every point `(r, z)`
  of the plane with `r > 0`.

## Relations

The modes are defined in `NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.AngularMode` proves `AngularModeStatement` from the weak
derivative on circles; `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` proves
`ModeIntegrableStatement`. The statements are used by the modules on the fluxes, on the energy
forms and on the relations of a cell layout.

## What stays open

The module states the two propositions and does not prove them.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def ModeIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeVec m n v p.1 p.2 a) K.rect ∧
      ∀ b : Fin 3, IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p) K.rect

def AngularModeStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * gradMode m n G 0 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 0 - modeVec m n v p.1 p.2 1 ∧
      (p.1 : ℂ) * gradMode m n G 1 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 1 + modeVec m n v p.1 p.2 0 ∧
      (p.1 : ℂ) * gradMode m n G 2 1 p = ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 2

end CellFormula

end CellCert

end Breakdown
