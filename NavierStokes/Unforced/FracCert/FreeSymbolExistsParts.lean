/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFreeNiceParts
public import NavierStokes.Unforced.Frac.StProfile
public import PDE.Analysis.Complex.Definitions

/-!
# The explicit solution symbol of the free problem and the statements of its properties

## Motivation

On the Fourier side the free problem of the steady fractional equation is a transport
equation with a damping term. This module defines its solution by integration along the
characteristics and states the properties that make it a profile symbol, one proposition
for each lemma. It serves the analogue with fractional dissipation of the step "a
certificate gives a weak profile" (question `unforced`).

## The idea

For a nice symbol `s` the solution is
`w(ξ) = ∫₀^∞ e^(-(1-2/α)τ) e^(-(e^τ - 1)(2π|ξ|)^(2α)) R_τ s(e^(τ/(2α)) R_τ⁻¹ ξ) dτ`, where
`R_τ` is the rotation by the angle `aτ` about the axis, acting on points by
`axialRotationFormula` and on complex vectors by `axialRotationC`. The point
`e^(τ/(2α)) R_τ⁻¹ ξ` moves outward along the characteristic, and the second exponential is
the damping by the fractional dissipation collected along it. The propositions say that
`w` is smooth away from the origin, that its derivative of order `j` is at most
`C |ξ|^(2α-4-j)` (near the origin, and everywhere), that it solves the equation, and that
it keeps the symmetry of the class.

## Main results

The module has only definitions: three objects and five propositions.

* **definition** `Breakdown.SteadyCert.freeSolution`: the symbol `w` above.
* **definition** `Breakdown.SteadyCert.freeWeight`: the scalar weight
  `e^(-(1-2/α)τ) e^(-(e^τ - 1)(2π|ξ|)^(2α))`.
* **definition** `Breakdown.SteadyCert.axialRotationC`: the rotation by `θ` about the third
  axis on `ℂ³`.
* **definition** `Breakdown.SteadyCert.FreeSolutionSmoothStatement`: for `1 < α < 5/4` and a
  nice `s`, `freeSolution α a s` is smooth on `ξ ≠ 0`.
* **definition** `Breakdown.SteadyCert.FreeSolutionBoundStatement`,
  `Breakdown.SteadyCert.FreeSolutionSmallBoundStatement`: for every `j` the derivative of
  order `j` is at most `C |ξ|^(2α-4-j)`, for all `ξ ≠ 0`, and for `0 < |ξ| < ρ` with some
  `ρ > 0`.
* **definition** `Breakdown.SteadyCert.FreeSolutionEquationStatement`:
  `profileSymbolLhs α a (freeSolution α a s) ξ = s ξ` for `ξ ≠ 0`.
* **definition** `Breakdown.SteadyCert.FreeSolutionClassStatement`: if `niceField s` has the
  symmetry `IsClassField m`, so has `niceField (freeSolution α a s)`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.StFreeNiceParts`
(`Breakdown.SteadyCert.profileSymbolLhs`, `Breakdown.SteadyCert.IsProfileSymbol`) and
`NavierStokes.Unforced.Frac.StProfile` (`Breakdown.axialRotationFormula`). The propositions
are proved in the modules `NavierStokes.Unforced.FracCert.FreeSymbolExistsSmooth`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsBound`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsSmall`,
`NavierStokes.Unforced.FracCert.FreeSymbolExistsEquation` and
`NavierStokes.Unforced.FracCert.FreeSymbolExistsClass`;
`Breakdown.SteadyCert.freeSymbolExists_of` combines them.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves all five
propositions without further hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def axialRotationC (θ : ℝ) (z : Coef) : Coef :=
  EuclideanSpace.single 0 ((Real.cos θ : ℂ) * z 0 - (Real.sin θ : ℂ) * z 1) +
    EuclideanSpace.single 1 ((Real.sin θ : ℂ) * z 0 + (Real.cos θ : ℂ) * z 1) + EuclideanSpace.single 2 (z 2)

def freeWeight (α : ℝ) (τ : ℝ) (ξ : Space) : ℝ :=
  Real.exp (-((1 - 2 / α) * τ)) * Real.exp (-((Real.exp τ - 1) * freqPow (2 * α) ξ))

def freeSolution (α a : ℝ) (s : Space → Coef) (ξ : Space) : Coef :=
  ∫ τ in Set.Ioi (0 : ℝ), freeWeight α τ ξ •
    axialRotationC (a * τ) (s (Real.exp (τ / (2 * α)) • axialRotationFormula (-(a * τ)) ξ))

def FreeSolutionSmoothStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (s : Space → Coef), Freq.IsNiceSymbol s →
    ContDiffOn ℝ ∞ (freeSolution α a s) {ξ | ξ ≠ 0}

def FreeSolutionBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (s : Space → Coef), Freq.IsNiceSymbol s →
    ∀ j : ℕ, ∃ C : ℝ, ∀ ξ : Space, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ j (freeSolution α a s) ξ‖ ≤ C * ‖ξ‖ ^ (2 * α - 4 - (j : ℝ))

def FreeSolutionSmallBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (s : Space → Coef), Freq.IsNiceSymbol s →
    ∀ j : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, ∀ ξ : Space, ξ ≠ 0 → ‖ξ‖ < ρ →
      ‖iteratedFDeriv ℝ j (freeSolution α a s) ξ‖ ≤ C * ‖ξ‖ ^ (2 * α - 4 - (j : ℝ))

def FreeSolutionEquationStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (s : Space → Coef), Freq.IsNiceSymbol s →
    ∀ ξ : Space, ξ ≠ 0 → profileSymbolLhs α a (freeSolution α a s) ξ = s ξ

def FreeSolutionClassStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (s : Space → Coef), Freq.IsNiceSymbol s →
    IsClassField m (Freq.niceField s) → IsClassField m (Freq.niceField (freeSolution α a s))

end SteadyCert

end Breakdown
