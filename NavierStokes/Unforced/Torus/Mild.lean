/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Lattice
public import PDE.Analysis.Complex.Definitions

/-!
# Mild solutions of the Navier–Stokes equations on the torus

A curve `u` in `V` is a mild solution of the Navier–Stokes equations on the torus, with viscosity
one, if it is continuous and `u(t) = heat (t - a) u(a) + ∫ₐᵗ kernel (t - s) (u s) (u s) ds`.
`Breakdown.Periodic.IsMildOn` asks this on the half-open interval `[a, b)` and
`Breakdown.Periodic.IsMildOnIcc` on the closed interval `[a, b]`.
`NavierStokes.Unforced.Torus.StatementsAnalysis` and `NavierStokes.Unforced.Torus.StatementsSmooth`
state `MildUniqueness`, `SmoothPeriodicIsMild` and `TorusBlowup` with them.

## Motivation

What does it mean that a curve in the space `V` solves the Navier–Stokes equations on the
torus? This module gives the definition that the torus chain (question `unforced`) uses: the
Duhamel formula with the heat operator and the bilinear kernel, with viscosity one. The
construction, the uniqueness and the final statement of the folder are phrased with it.

## The idea

A curve `u` in `V` is a mild solution on an interval that starts at `a` if it is continuous
there and, for every `t` of the interval, the function `s ↦ kernel (t - s) (u s) (u s)` is
integrable on `[a, t]` and `u(t) = heat (t - a) u(a) + ∫ₐᵗ kernel (t - s) (u s) (u s) ds`. The
kernel contains the heat flow, the projection on divergence-free fields and the factor `-½`
of the symmetrized advection term, so this is the integral form of
`∂ₜu + P (u·∇)u = Δu`. There are two versions, on a half-open and on a closed interval.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.IsMildOn`: the curve is continuous on `[a, b)` and the
  Duhamel formula holds at every `t` in `[a, b)`.
* **definition** `Breakdown.Periodic.IsMildOnIcc`: the same on the closed interval `[a, b]`.

## Relations

`Breakdown.Periodic.heat` and `Breakdown.Periodic.kernel` are defined in
`NavierStokes.Unforced.Torus.Lattice`. The propositions `Breakdown.Periodic.MildUniqueness`,
`Breakdown.Periodic.SmoothPeriodicIsMild` and `Breakdown.Periodic.TorusBlowup` of
`NavierStokes.Unforced.Torus.StatementsAnalysis` and
`NavierStokes.Unforced.Torus.StatementsSmooth` are stated with these definitions. They agree
with the definitions of mild solutions for a `Breakdown.HeatBilinear`, applied to the frame
of scale one of the torus.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

/-- The curve `u` in `V` is a mild solution on the torus on the interval `[a, b)`. That is, `u` is
continuous on `[a, b)` and, for every `t` in `[a, b)`, the function `s ↦ kernel (t - s) (u s) (u s)`
is integrable on `[a, t]` and `u(t) = heat (t - a) u(a) + ∫ₐᵗ kernel (t - s) (u s) (u s) ds`. The
propositions `Breakdown.Periodic.TorusBlowup`, `Breakdown.Periodic.MildUniqueness` and
`Breakdown.Periodic.GlueMild` are stated with it. -/
def IsMildOn (u : ℝ → V) (a b : ℝ) : Prop :=
  ContinuousOn u (Ico a b) ∧
    ∀ t ∈ Ico a b, IntervalIntegrable (fun s => kernel (t - s) (u s) (u s)) volume a t ∧
      u t = heat (t - a) (u a) + ∫ s in a..t, kernel (t - s) (u s) (u s)

/-- The curve `u` in `V` is a mild solution on the torus on the closed interval `[a, b]`. That is,
`u` is continuous on `[a, b]` and, for every `t` in `[a, b]`, `s ↦ kernel (t - s) (u s) (u s)` is
integrable on `[a, t]` and `u t = heat (t - a) (u a) + ∫ s in a..t, kernel (t - s) (u s) (u s)`. -/
def IsMildOnIcc (u : ℝ → V) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => kernel (t - s) (u s) (u s)) volume a t ∧
      u t = heat (t - a) (u a) + ∫ s in a..t, kernel (t - s) (u s) (u s)

end Breakdown.Periodic
