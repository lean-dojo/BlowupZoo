/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs

/-!
# Statement: the quadratic term of a field of second order is square integrable

## Motivation

The nonlinear term of the steady problem, `G v = (v·∇)v`, is treated as a right side in `L²`.
Several proofs take this fact as a hypothesis. This module states it. It serves the step "a
certificate gives a weak rotating profile" of the analogue with fractional dissipation
(question `unforced`); the cell chain reaches the module too.

## The idea

A field of second order has its velocity in `L⁶` and its gradient in `L²` with a weak
derivative in `L²`. The gradient is then in `L⁶` as well, and the product of the gradient with
the velocity is in `L²`.

## Main results

The module has one definition.

* **definition** `Breakdown.SteadyCert.QuadraticSquareIntegrableStatement`: for every `m` and
  every field of second order `(v, G, H)`, the field `y ↦ G(y) (v(y))` is in `L²`.

## Relations

`IsSecondOrderField` is defined in `NavierStokes.Unforced.FracCert.Defs`. The proposition is
proved in `NavierStokes.Unforced.FracCert.QuadraticSquare` and is a hypothesis in
`NavierStokes.Unforced.FracCert.HeldExists`, `NavierStokes.Unforced.FracCert.ActiveEnclosure`
and `NavierStokes.Unforced.FracCert.HeldWeakProfileParts`.

## What stays open

Nothing is claimed here: the module only states one proposition.
-/

@[expose] public section

namespace Breakdown.SteadyCert

open MeasureTheory

def QuadraticSquareIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → MemLp (fun y => G y (v y)) 2 volume

end Breakdown.SteadyCert
