/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions: the Sobolev norm of real order and the heat part

The persistence of regularity on the Fourier side works with Sobolev norms of real order and with
the heat part of a solution. `Breakdown.SmoothFlow.fracNormSq` is the squared norm
`∫ (1 + |ξ|²)^r |f(ξ)|² dξ` of real order `r`, with values in `[0, ∞]`, and
`Breakdown.SmoothFlow.heatPart` is the symbol `e^{-4π²(t-a)|ξ|²} f(ξ)`, the first term of the
Duhamel formula. `NavierStokes.Unforced.Uniqueness.RegPersistAux` proves their basic properties, and
`NavierStokes.Unforced.Uniqueness.RegPersist` uses both.

## Motivation

The persistence of regularity along a solution on the Fourier side works with Sobolev norms of
real order and with the heat part of the solution. This module defines both. It serves the
regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The squared Sobolev norm of real order `r` of a symbol `f` is `∫ (1 + |ξ|²)^r |f(ξ)|² dξ`, with
values in `[0, ∞]`. The heat part of `f` from the time `a` is the symbol
`e^{-4π²(t-a)|ξ|²} f(ξ)`, the first term of the Duhamel formula.

## Main results

The module contains only definitions.

* **definition** `Breakdown.SmoothFlow.fracNormSq`: `∫ (1 + |ξ|²)^r |f(ξ)|² dξ` for real `r`.
* **definition** `Breakdown.SmoothFlow.heatPart`: the symbol `e^{-4π²(t-a)|ξ|²} f(ξ)`.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by the modules
`RegPersistAux*` of this folder and by modules of the folder `Frac`, among them
`NavierStokes.Unforced.Frac.RegPowerPersist` and `NavierStokes.Unforced.Frac.StSpaceReg`.

## What stays open

Nothing is claimed: the module has no theorem.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- `∫ (1 + |ξ|²)^r |f(ξ)|² dξ` for real `r`. -/
def fracNormSq (r : ℝ) (f : Space → Coef) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * ‖f ξ‖ₑ ^ 2

/-- The symbol `e^(-4π²(t-a)|ξ|²) f(ξ)`. -/
def heatPart (a : ℝ) (f : Space → Coef) (t : ℝ) (ξ : Space) : Coef :=
  ((heatSymbol (t - a) ξ : ℝ) : ℂ) • f ξ

end Breakdown.SmoothFlow
