/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# A cutoff that keeps a field divergence free: definitions and statements

The product of a bump `χ` and a divergence-free field `g` is not divergence free, so the cutoff is
corrected with the vector potential `A(x) = ∫₀¹ s g(x₀ + s (x - x₀)) × (x - x₀) ds`. The central
definition is `Breakdown.Periodic.cutoffField`, the field `χ g + ∇χ × A`. The propositions
`Breakdown.Periodic.HomotopyCurl` and `Breakdown.Periodic.CutoffDivergenceFree` state that `A` is
smooth with `curl A = g` and that the cut-off field is smooth and divergence free.
`NavierStokes.Unforced.Torus.Cutoff` proves both, and `NavierStokes.Unforced.Torus.StatementsApprox`
uses `cutoffField` to define the approximate field.

## Motivation

The self-similar solution must be cut off near the centre of the cell, and the product of a
bump and a divergence-free field is not divergence free. How is the cutoff corrected? This
module defines the corrected cutoff and states that it works (question `unforced`), for the
approximate solution of the chain `torus`.

## The idea

A smooth divergence-free field `g` on `ℝ³` is the curl of the vector potential
`A(x) = ∫₀¹ s g(x₀ + s (x - x₀)) × (x - x₀) ds`, the homotopy formula with base point `x₀`.
For a smooth function `χ` the field `χ g + ∇χ × A` is the curl of `χ A`, so it is divergence
free. It equals `g` where `χ = 1` and vanishes where `χ = 0`.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.cross`, `Breakdown.Periodic.partialAt`,
  `Breakdown.Periodic.curlAt`: the cross product on `ℝ³`, a partial derivative of a component,
  and the curl.
* **definition** `Breakdown.Periodic.homotopyPotential`: the vector potential `A` above.
* **definition** `Breakdown.Periodic.HomotopyCurl`: for every `x₀` and every smooth
  divergence-free `g`, the potential is smooth and its curl is `g`.
* **definition** `Breakdown.Periodic.cutoffField`: the field `χ g + ∇χ × A`.
* **definition** `Breakdown.Periodic.CutoffDivergenceFree`: for smooth `χ` and smooth
  divergence-free `g`, the field `cutoffField χ x₀ g` is smooth and divergence free.

## Relations

The module uses only the operators of `NavierStokes.Unforced.Defs`. The two propositions are
proved by `Breakdown.Periodic.homotopyCurl` and `Breakdown.Periodic.cutoffDivergenceFree` of
`NavierStokes.Unforced.Torus.Cutoff`. `NavierStokes.Unforced.Torus.StatementsApprox` uses
`cutoffField` to define the approximate field.

## What stays open

The module proves nothing; the two statements are proved in `NavierStokes.Unforced.Torus.Cutoff`
in the generality stated here.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def cross (a b : Space) : Space := WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

def partialAt (v : Space → Space) (i j : Fin 3) (x : Space) : ℝ := (fderiv ℝ v x (unitVector i)) j

def curlAt (v : Space → Space) (x : Space) : Space :=
  WithLp.toLp 2 ![partialAt v 1 2 x - partialAt v 2 1 x, partialAt v 2 0 x - partialAt v 0 2 x,
    partialAt v 0 1 x - partialAt v 1 0 x]

/-- The field `A(x) = ∫₀¹ s g(x₀ + s (x - x₀)) × (x - x₀) ds`. It is the homotopy formula with base
point `x₀` for a vector potential of the field `g`. -/
def homotopyPotential (x₀ : Space) (g : Space → Space) (x : Space) : Space :=
  ∫ s in (0 : ℝ)..1, s • cross (g (x₀ + s • (x - x₀))) (x - x₀)

/-- The proposition that for every `x₀` and every smooth divergence-free `g` the field
`homotopyPotential x₀ g` is smooth and its curl is `g`. -/
def HomotopyCurl : Prop :=
  ∀ (x₀ : Space) (g : Space → Space), ContDiff ℝ ∞ g → (∀ x, divergenceAt g x = 0) →
    ContDiff ℝ ∞ (homotopyPotential x₀ g) ∧ ∀ x, curlAt (homotopyPotential x₀ g) x = g x

/-- The field `χ g + ∇χ × A`, where `A = homotopyPotential x₀ g`. -/
def cutoffField (χ : Space → ℝ) (x₀ : Space) (g : Space → Space) (x : Space) : Space :=
  χ x • g x + cross (gradientAt χ x) (homotopyPotential x₀ g x)

/-- The proposition that for smooth `χ` and smooth divergence-free `g` the field
`cutoffField χ x₀ g` is smooth and divergence free, for every `x₀`. -/
def CutoffDivergenceFree : Prop :=
  ∀ (χ : Space → ℝ) (x₀ : Space) (g : Space → Space), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ g →
    (∀ x, divergenceAt g x = 0) →
      ContDiff ℝ ∞ (cutoffField χ x₀ g) ∧ ∀ x, divergenceAt (cutoffField χ x₀ g) x = 0

end Breakdown.Periodic
