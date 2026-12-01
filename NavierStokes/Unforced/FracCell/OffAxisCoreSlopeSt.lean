/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.OffAxisCoreWeakSt

/-!
# Statements: a shape field is Lipschitz and differentiable almost everywhere

## Motivation

This module states the two properties of a shape field from which its weak gradient follows.
They are the last two steps of the smoothing bound of a block away from the axis. It serves the
analogue with fractional dissipation, in the spectral bound of the rows of the cell certificate
(question `unforced`).

## The idea

Both statements are about a block with `0 < R₀ < R₁`, `0 ≤ Z₀ < Z₁` and coefficients `Q(r, z)`
of class `C¹` on `ℝ²` that vanish on the four sides of the rectangle of each solid. The shape
field is zero outside the two solids, and the vanishing of `Q` on the sides makes it continuous
across their boundary. The first statement says that the field is Lipschitz on `ℝ³`. The second
says that at almost every point it has the Fréchet derivative given by the explicit matrix field
`shapeGradField g (shapeGradCoef g Q)`: the derivatives in `r` and in `z`, and the angular
derivative divided by `r`.

## Main results

The module has two definitions, both propositions, and no theorem.

* **definition** `Breakdown.CellCert.Spectral.ShapeSlopeStatement`: for all such blocks and
  coefficients there is a constant `K` such that `shapeField g Q` is Lipschitz with the constant
  `K`.
* **definition** `Breakdown.CellCert.Spectral.ShapeDerivStatement`: for all such blocks and
  coefficients, `shapeField g Q` has the Fréchet derivative
  `shapeGradField g (shapeGradCoef g Q) y` at almost every `y`.

## Relations

The hypotheses on the block and on `Q` are those of
`Breakdown.CellCert.Spectral.ShapeWeakStatement` in
`NavierStokes.Unforced.FracCell.OffAxisCoreWeakSt`. `NavierStokes.Unforced.FracCell.ShapeGrad`
proves both statements, `NavierStokes.Unforced.FracCell.OffAxisCoreSlope` derives the weak
gradient from them, and `NavierStokes.Unforced.FracCell.SpectralAssembly` composes the two.

## What stays open

Nothing is proved here: the module only states the two propositions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def ShapeSlopeStatement : Prop :=
  ∀ (g : CellBlock) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ), 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    (∀ s c t, ContDiff ℝ 1 (Function.uncurry (Q s c t))) →
    (∀ s c t z, Q s c t g.innerRadius z = 0) → (∀ s c t z, Q s c t g.outerRadius z = 0) →
    (∀ s c t r, Q s c t r (solidLower g s) = 0) → (∀ s c t r, Q s c t r (solidUpper g s) = 0) →
      ∃ K : NNReal, LipschitzWith K (shapeField g Q)

def ShapeDerivStatement : Prop :=
  ∀ (g : CellBlock) (Q : Fin 2 → Fin 3 → Fin 2 → ℝ → ℝ → ℝ), 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    (∀ s c t, ContDiff ℝ 1 (Function.uncurry (Q s c t))) →
    (∀ s c t z, Q s c t g.innerRadius z = 0) → (∀ s c t z, Q s c t g.outerRadius z = 0) →
    (∀ s c t r, Q s c t r (solidLower g s) = 0) → (∀ s c t r, Q s c t r (solidUpper g s) = 0) →
      ∀ᵐ y ∂(volume : Measure Space), HasFDerivAt (shapeField g Q) (shapeGradField g (shapeGradCoef g Q) y) y

end Spectral

end CellCert

end Breakdown
