/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StEnergyProof

/-!
# Statement: a weak gradient restricts to a weak derivative on almost every circle

The relations between the angular modes of a field and of its gradient come from an integration by
parts in the angle, on almost every circle about the axis.
`Breakdown.CellCert.CellEnergy.CircleWeakStatement` states it: for locally integrable `f` with
locally integrable weak gradient `g` and smooth `2π` periodic `w`,
`∫ w(θ) r ⟨g, e_θ⟩ dθ = -∫ w'(θ) f dθ` for almost every `(r, z)` with `r > 0`. The integrals run
over one period. `Breakdown.CellCert.CellEnergy.circleWeak` of
`NavierStokes.Unforced.FracCell.CircleWeak` proves it, and
`NavierStokes.Unforced.FracCell.AngularMode` uses it.

## Motivation

The relations between the angular modes of a field and of its gradient come from an
integration by parts in the angle. The field has only a weak gradient, so the integration by
parts is available on almost every circle about the axis, not on every circle. This module
states that fact. It serves the analogue with fractional dissipation, in the bound of one cell
(question `unforced`); the cell layer of the unforced equations uses it too.

## The idea

Let `f` be a locally integrable function on `ℝ³` with a locally integrable weak gradient `g`.
On the circle of radius `r` at height `z` the derivative of `f` in the angle should be
`r ⟨g, e_θ⟩`, with `e_θ` the angular unit vector. Tested with a smooth periodic function `w`
this reads `∫ w(θ) · r ⟨g, e_θ⟩ dθ = -∫ w'(θ) f dθ` over one period. Testing the weak gradient
with products of `w` and functions of `(r, z)` gives the identity for almost every `(r, z)`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CellEnergy.CircleWeakStatement`: for locally integrable
  `f : ℝ³ → ℝ` and `g : ℝ³ → ℝ³` with `g` the weak gradient of `f`: for almost every `(r, z)`
  with `r > 0`, the functions `θ ↦ f(r, θ, z)` and `θ ↦ ⟨g(r, θ, z), e_θ⟩` are integrable on
  `(0, 2π)`; and for every smooth `2π` periodic `w : ℝ → ℂ`, the identity above holds for
  almost every `(r, z)` with `r > 0`.

## Relations

`NavierStokes.Unforced.FracCell.CircleWeak` proves the statement.
`NavierStokes.Unforced.FracCell.AngularMode`, `NavierStokes.Unforced.FracCell.AngularFrame` and
`NavierStokes.Unforced.FracCell.AngularHeightMode` use it for the relations between the modes;
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` passes it on.

## What stays open

The module states the proposition and does not prove it.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis SteadyCert

/-- The proposition that a weak gradient can be integrated by parts on almost every circle about the
axis. For locally integrable `f : ℝ³ → ℝ` and `g : ℝ³ → ℝ³` with `g` the weak gradient of `f`, and
almost every `(r, z)` with `r > 0`, the functions `θ ↦ f(cylPoint r θ z)` and
`θ ↦ ⟨g(cylPoint r θ z), angularUnit θ⟩` are integrable on `(0, 2π)`. For every smooth `2π` periodic
`w : ℝ → ℂ` and almost every such `(r, z)`, `∫ w(θ) r ⟨g, angularUnit θ⟩ dθ = -∫ w'(θ) f dθ` over
`(0, 2π)`. -/
def CircleWeakStatement : Prop :=
  ∀ (f : Space → ℝ) (g : Space → Space), LocallyIntegrable f volume → LocallyIntegrable g volume →
    (∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * f y = -∫ y, φ y * inner ℝ (g y) (unitVector j)) →
    (∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      IntervalIntegrable (fun θ => f (cylPoint p.1 θ p.2)) volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun θ => inner ℝ (g (cylPoint p.1 θ p.2)) (angularUnit θ)) volume 0
        (2 * Real.pi)) ∧
    ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → Function.Periodic w (2 * Real.pi) →
      ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
            w θ * ((p.1 * inner ℝ (g (cylPoint p.1 θ p.2)) (angularUnit θ) : ℝ) : ℂ) =
          -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv w θ * (f (cylPoint p.1 θ p.2) : ℂ)

end Breakdown.CellCert.CellEnergy
