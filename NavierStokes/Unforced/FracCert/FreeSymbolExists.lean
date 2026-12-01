/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.FreeSymbolExistsBasic
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsSmooth
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsEquation
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsClass
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsBound
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsExp
public import NavierStokes.Unforced.FracCert.FreeSymbolExistsCore
import PDE.Analysis.Complex.Definitions

/-!
# The free problem on the Fourier side has a solution symbol

## Motivation

For a nice right side with symbol `s` the free problem of the steady fractional equation
becomes a transport equation for the symbol `w` of the solution. This module collects the
properties of the explicit solution and so proves that a solution symbol exists, the
proposition `FreeSymbolExistsStatement`. It serves the analogue with fractional dissipation
of the step "a certificate gives a weak profile" (question `unforced`).

## The idea

The equation is
`(1 - 2/α) w - (1/(2α)) (ξ·∇)w + a ((e₃×ξ)·∇w - e₃×w) + (2π|ξ|)^(2α) w = s`. Integration
along its characteristics gives
`w(ξ) = ∫₀^∞ e^(-(1-2/α)τ) e^(-(e^τ - 1)(2π|ξ|)^(2α)) R_τ s(e^(τ/(2α)) R_τ⁻¹ ξ) dτ`, with
`R_τ` the rotation by `aτ` (`freeSolution α a s`). Because `s` has compact support the
integrand vanishes for large `τ`, and the growing factor `e^((2/α - 1)τ)` gives the
singularity `|ξ|^(2α-4)` at the origin. The module assembles: `w` is smooth away from
zero, vanishes for large `ξ`, has the derivative bounds `C |ξ|^(2α-4-j)`, is divergence
free and symmetric under `ξ ↦ -ξ`, keeps the symmetry of the class, and solves the
equation.

## Main results

* **all** `Breakdown.SteadyCert.freeSymbolExists`: the proposition
  `FreeSymbolExistsStatement`: for `1 < α < 5/4`, every `a`, `m` and nice symbol `s` with
  `IsClassField m (niceField s)` there is `w` with `IsProfileSymbol α w`,
  `IsClassField m (niceField w)` and `profileSymbolLhs α a w ξ = s ξ` for all `ξ ≠ 0`. No
  hypothesis.
* **all** `Breakdown.SteadyCert.freeSymbolExists_of`: the same from the four statements
  `FreeSolutionSmoothStatement`, `FreeSolutionBoundStatement`,
  `FreeSolutionEquationStatement`, `FreeSolutionClassStatement`, with `w = freeSolution α a s`.
* **all** `Breakdown.SteadyCert.freeSymbolExists_of_small`,
  `Breakdown.SteadyCert.freeSymbolExists_of_core`: the same from the bound near the origin
  (`FreeSolutionSmallBoundStatement`), and from the bound of the integral without the
  exponential factor (`FreeCoreBoundStatement`).

## Relations

The module imports seven modules, which prove the parts:
`NavierStokes.Unforced.FracCert.FreeSymbolExistsBasic`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsSmooth`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsEquation`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsClass`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsBound`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsExp` and
`NavierStokes.Unforced.FracCert.FreeSymbolExistsCore`.
`Breakdown.SteadyCert.FreeSymbolExistsStatement` is defined in
`NavierStokes.Unforced.FracCert.StFreeNiceParts`. `NavierStokes.Unforced.FracCert.Main`
passes the result to `Breakdown.SteadyCert.freeExistsNice_of`.

## What stays open

Nothing: the statement is proved without hypotheses.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

open FreeSymbolExistsInternal in
theorem freeSymbolExists_of (h1 : FreeSolutionSmoothStatement) (h2 : FreeSolutionBoundStatement)
    (h3 : FreeSolutionEquationStatement) (h4 : FreeSolutionClassStatement) : FreeSymbolExistsStatement := by
  intro α hα1 hα2 a m s hs hcls
  refine ⟨freeSolution α a s, ⟨h1 α hα1 hα2 a s hs, support_zero (by linarith) hs, h2 α hα1 hα2 a s hs,
    conjSymmetric hs, divergence hs⟩, h4 α hα1 hα2 a m s hs hcls, h3 α hα1 hα2 a s hs⟩

theorem freeSymbolExists_of_small (h : FreeSolutionSmallBoundStatement) : FreeSymbolExistsStatement :=
  freeSymbolExists_of freeSolutionSmooth (freeSolutionBound_of h) freeSolutionEquation freeSolutionClass

theorem freeSymbolExists_of_core (h : FreeCoreBoundStatement) : FreeSymbolExistsStatement :=
  freeSymbolExists_of_small (Breakdown.SteadyCert.FreeSymbolSmallInternal.small_of h Breakdown.SteadyCert.FreeSymbolExpInternal.exp_bound)

theorem freeSymbolExists : FreeSymbolExistsStatement := freeSymbolExists_of_core Breakdown.SteadyCert.FreeSymbolCoreInternal.core_bound

end SteadyCert

end Breakdown
