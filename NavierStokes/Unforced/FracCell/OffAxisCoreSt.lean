/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FieldWitnessSt
public import NavierStokes.Unforced.FracCell.CylIntegral

/-!
# Statements: norm and gradient energy of a shape field on a block away from the axis

## Motivation

This module states the two formulas that turn integrals over space of a shape field into
integrals over the rectangle of its block. The smoothing bound of a block away from the axis is
derived from them. It serves the analogue with fractional dissipation, in the spectral bound of
the rows of the cell certificate (question `unforced`).

## The idea

A block has two solids: the rectangle `R₀ ≤ r ≤ R₁`, `Z₀ ≤ z ≤ Z₁` rotated about the axis
(`s = 0`), and its mirror image (`s = 1`), where `z` runs over `[-Z₁, -Z₀]`. On each solid a
shape field has the components `cos(mθ) f₀(r, z) + sin(mθ) f₁(r, z)` in the cylindrical frame.
Integration in `θ` replaces the trigonometric factors by the weights
`w_t = ∫_{-π}^{π} trig_t(mθ)² dθ`. The norm statement is an identity. The gradient statement is
an inequality, because the angular derivative is bounded by `(m + 1)²/R₀²` times the squares of
the coefficients.

## Main results

The module has five definitions and no theorem.

* **definition** `Breakdown.CellCert.Spectral.solidLower`,
  `Breakdown.CellCert.Spectral.solidUpper`: the ends of the interval of `z` of the solid `s`,
  that is `Z₀`, `Z₁` for `s = 0` and `-Z₁`, `-Z₀` for `s = 1`.
* **definition** `Breakdown.CellCert.Spectral.trigWeight`:
  `trigWeight m t = ∫_{-π}^{π} trigMode t (mθ)² dθ`, with `trigMode 0 = cos` and
  `trigMode 1 = sin`.
* **definition** `Breakdown.CellCert.Spectral.ShapeNormStatement`: for `0 < R₀ < R₁`,
  `0 ≤ Z₀ < Z₁` and continuous coefficients `f`, the field `shapeField g f` is in `L²` and
  `∫ ‖shapeField g f‖² = Σ_{s,c,t} trigWeight m t · ∫∫ f_{s,c,t}² r dz dr` over the rectangle of
  the solid `s`.
* **definition** `Breakdown.CellCert.Spectral.ShapeGradStatement`: for the same blocks and
  coefficients `Q` of class `C¹` that vanish on the four sides of each rectangle, there is a
  measurable matrix field `D` with `entrySq D` integrable, which is the weak gradient of
  `shapeField g Q`, has the mode form of the block (`ModeGradient`) and satisfies
  `∫ entrySq D ≤ Σ_{s,c,t} trigWeight m t · ∫∫ (|∂_r Q|² + |∂_z Q|² + (m + 1)²/R₀² Q²) r dz dr`.

## Relations

Uses `Breakdown.CellCert.Spectral.shapeField`, `Breakdown.CellCert.Spectral.ModeGradient` and
the block data `Breakdown.CellCert.Spectral.CellBlock`.
`NavierStokes.Unforced.FracCell.OffAxisCoreNorm` proves the norm statement,
`NavierStokes.Unforced.FracCell.OffAxisCoreGrad` derives the gradient statement from the weak
gradient, and `NavierStokes.Unforced.FracCell.OffAxisCore` uses both.

## What stays open

Nothing is proved here: the module only states the definitions and the two propositions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def solidLower (g : CellBlock) (s : Fin 2) : ℝ := if s = 0 then g.lowerHeight else -g.upperHeight

def solidUpper (g : CellBlock) (s : Fin 2) : ℝ := if s = 0 then g.upperHeight else -g.lowerHeight

def trigWeight (m : ℕ) (t : Fin 2) : ℝ := ∫ θ in (-Real.pi)..Real.pi, trigMode t ((m : ℝ) * θ) ^ 2

def ShapeNormStatement : Prop :=
  ∀ (g : CellBlock) (f : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ), 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    (∀ s c t, Continuous (Function.uncurry (f s c t))) →
      MemLp (shapeField g f) 2 volume ∧
        ∫ y, ‖shapeField g f y‖ ^ 2 = ∑ s : Fin 2, ∑ c : Fin 3, ∑ t : Fin 2, trigWeight g.mode t *
          ∫ r in g.innerRadius..g.outerRadius, ∫ z in solidLower g s..solidUpper g s, f s c t r z ^ 2 * r

def ShapeGradStatement : Prop :=
  ∀ (g : CellBlock) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ), 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    (∀ s c t, ContDiff ℝ 1 (Function.uncurry (Q s c t))) →
    (∀ s c t z, Q s c t g.innerRadius z = 0) → (∀ s c t z, Q s c t g.outerRadius z = 0) →
    (∀ s c t r, Q s c t r (solidLower g s) = 0) → (∀ s c t r, Q s c t r (solidUpper g s) = 0) →
      ∃ D : Space → (Space →L[ℝ] Space), AEStronglyMeasurable D volume ∧
        Integrable (fun y => entrySq (D y)) ∧ IsWeakGradientOf (shapeField g Q) D ∧ ModeGradient g D ∧
        ∫ y, entrySq (D y) ≤ ∑ s : Fin 2, ∑ c : Fin 3, ∑ t : Fin 2, trigWeight g.mode t *
          ∫ r in g.innerRadius..g.outerRadius, ∫ z in solidLower g s..solidUpper g s,
            (deriv (fun x => Q s c t x z) r ^ 2 + deriv (fun w => Q s c t r w) z ^ 2
              + (g.mode + 1 : ℝ) ^ 2 / g.innerRadius ^ 2 * Q s c t r z ^ 2) * r

end Spectral

end CellCert

end Breakdown
