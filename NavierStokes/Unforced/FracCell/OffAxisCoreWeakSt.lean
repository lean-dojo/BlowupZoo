/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.OffAxisCoreSt

/-!
# Statement: the explicit gradient of a shape field is its weak gradient

## Motivation

The gradient energy of a shape field is computed from an explicit candidate for its gradient.
This module defines the candidate and states that it is the weak gradient. It serves the
analogue with fractional dissipation, in the spectral bound of the rows of the cell certificate
(question `unforced`).

## The idea

In cylindrical coordinates the gradient of `Σ_c u_c e_c`, with
`u_c = cos(mθ) Q_{c,0}(r, z) + sin(mθ) Q_{c,1}(r, z)`, has in the frame `e_r, e_θ, e_z` the
columns `∂_r u`, `(1/r) ∂_θ u` and `∂_z u`. The derivative in `θ` acts on the trigonometric
factors, which gives `m Q_{c,1}` for the cosine and `-m Q_{c,0}` for the sine. It also acts on
the frame, since `∂_θ e_r = e_θ` and `∂_θ e_θ = -e_r`. The definition `angularCoef` collects
both. The factor `1/r` is written `1/max(r, R₀)`, which agrees with it on the block and is
defined for all `r`. The statement asks the coefficients to vanish on the sides of the
rectangle, so that the field is continuous across the boundary of the solids.

## Main results

The module has four definitions and no theorem.

* **definition** `Breakdown.CellCert.Spectral.shapeGradField`: the matrix field on the two solids
  of a block whose entry in the row `c` and the column `d` of the frame is
  `Σ_t trigMode t (mθ) · f_{s,c,d,t}(r, z)`.
* **definition** `Breakdown.CellCert.Spectral.angularCoef`: the coefficients of the angular
  derivative of the component `c`: `m Q_{c,1}` for `t = 0` and `-m Q_{c,0}` for `t = 1`, plus
  `-Q_{1,t}` for `c = 0` and `Q_{0,t}` for `c = 1`.
* **definition** `Breakdown.CellCert.Spectral.shapeGradCoef`: the coefficients of the gradient:
  `∂_r Q` in the column `0`, `angularCoef` divided by `max(r, R₀)` in the column `1`, and `∂_z Q`
  in the column `2`.
* **definition** `Breakdown.CellCert.Spectral.ShapeWeakStatement`: for `0 < R₀ < R₁`,
  `0 ≤ Z₀ < Z₁` and `Q` of class `C¹` that vanishes on the four sides of each rectangle,
  `shapeGradField g (shapeGradCoef g Q)` is the weak gradient of `shapeField g Q`
  (`IsWeakGradientOf`).

## Relations

Uses the definitions of `NavierStokes.Unforced.FracCell.OffAxisCoreSt` and
`Breakdown.SteadyCert.IsWeakGradientOf`. `NavierStokes.Unforced.FracCell.OffAxisCoreSlope` proves
the statement from the two statements of `NavierStokes.Unforced.FracCell.OffAxisCoreSlopeSt`, and
`NavierStokes.Unforced.FracCell.OffAxisCoreGrad` derives
`Breakdown.CellCert.Spectral.ShapeGradStatement` from it.
`NavierStokes.Unforced.FracCell.ShapeGrad` also uses the three definitions.

## What stays open

Nothing is proved here: the module only states the definitions and the proposition.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def shapeGradField (g : CellBlock) (f : Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ) (y : Space) :
    Space →L[ℝ] Space :=
  ∑ s : Fin 2, Set.indicator (cellSolid g s)
    (fun w => ∑ c : Fin 3, ∑ d : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
      * f s c d t (radialCoord w) (w 2)) • (innerSL ℝ (frameVector d w)).smulRight (frameVector c w)) y

def angularCoef (m : ℕ) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ) (s : Fin 2) (c : Fin 3) (t : Fin 2)
    (r z : ℝ) : ℝ :=
  (if t = 0 then (m : ℝ) * Q s c 1 r z else -((m : ℝ) * Q s c 0 r z))
    + (if c = 0 then -Q s 1 t r z else if c = 1 then Q s 0 t r z else 0)

def shapeGradCoef (g : CellBlock) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ) :
    Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ :=
  fun s c d t r z =>
    if d = 0 then deriv (fun x => Q s c t x z) r
    else if d = 1 then (max r g.innerRadius)⁻¹ * angularCoef g.mode Q s c t r z
    else deriv (fun x => Q s c t r x) z

def ShapeWeakStatement : Prop :=
  ∀ (g : CellBlock) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ), 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    (∀ s c t, ContDiff ℝ 1 (Function.uncurry (Q s c t))) →
    (∀ s c t z, Q s c t g.innerRadius z = 0) → (∀ s c t z, Q s c t g.outerRadius z = 0) →
    (∀ s c t r, Q s c t r (solidLower g s) = 0) → (∀ s c t r, Q s c t r (solidUpper g s) = 0) →
      IsWeakGradientOf (shapeField g Q) (shapeGradField g (shapeGradCoef g Q))

end Spectral

end CellCert

end Breakdown
