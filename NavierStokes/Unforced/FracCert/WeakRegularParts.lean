/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StWeakRegular
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions and statements for the regularity of a weak rotating profile

## Motivation

The proof that a weak rotating profile with all moments solves the profile equation at every
point is split into statements about the pressure, about each term of the residual and about
the pairings of the residual with test fields. This module defines the pressure and the
residual and states these parts. It serves the step "a weak rotating profile is a profile" of
the analogue with fractional dissipation (question `unforced`).

## The idea

For `U` in `X` the pressure is defined on the Fourier side, from the pressure symbol of the
symbol of `U`. The residual is the left side of the steady profile equation with viscosity
one, `drift V + (-Δ)^α V + (V·∇)V + ∇P`, for the field `V` of `U` and this pressure. The
statements say that the residual is continuous, that each term has the integrability needed
to pair it with test fields, and that the residual pairs to zero with three classes of test
fields.

## Main results

The module has definitions only.

* **definition** `Breakdown.FracCert.profilePressure`, `Breakdown.FracCert.profileResidual`:
  the pressure and the residual of `U`.
* **definition** `Breakdown.FracCert.PressureSmoothStatement`: for `U` with all moments the
  pressure is smooth.
* **definition** `Breakdown.FracCert.ResidualGrowthStatement`,
  `Breakdown.FracCert.ResidualWeightedStatement`: the residual is continuous and, divided by
  `1 + |y|`, is in `L²`; the second statement is the `L²` part alone.
* **definition** `Breakdown.FracCert.VelocityInverseWeightStatement`,
  `Breakdown.FracCert.VelocityGradientSquareStatement`,
  `Breakdown.FracCert.PowerSquareStatement`, `Breakdown.FracCert.AdvectionSquareStatement`,
  `Breakdown.FracCert.PressureGradientSquareStatement`: `V/(1 + |y|)`, `|∇V|`, `(-Δ)^α V`,
  `(V·∇)V` and `∇P` are in `L²`.
* **definition** `Breakdown.FracCert.ResidualNiceStatement`,
  `Breakdown.FracCert.ResidualGradientStatement`,
  `Breakdown.FracCert.ResidualAnnulusStatement`: the residual pairs to zero with nice fields
  (for a weak rotating profile); with fields whose symbol is smooth, real, of compact support,
  zero near the origin and parallel to `ξ`; and with the field of every smooth real symbol of
  compact support that is zero near the origin (for a weak rotating profile).

## Relations

The module imports `NavierStokes.Unforced.FracCert.StWeakRegular`. The statements are proved in
`NavierStokes.Unforced.FracCert.WeakRegular`,
`NavierStokes.Unforced.FracCert.PressureGradientSquare`,
`NavierStokes.Unforced.FracCert.ResidualNice`, `NavierStokes.Unforced.FracCert.ResidualGradient`
and `NavierStokes.Unforced.FracCert.DecayFixedPointWeight`.
`NavierStokes.Unforced.FracCert.DecayPressureParts` imports the module for the pressure.

## What stays open

Nothing is claimed here: the module only defines and states.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def profilePressure (U : X) : Space → ℝ := physScalar (pressureSymbol (symbolX U))

def profileResidual (α a : ℝ) (U : X) : Space → Space :=
  rotatingProfileResidual α a 1 (physField (symbolX U)) (profilePressure U)

def PressureSmoothStatement : Prop :=
  ∀ U : X, HasAllMoments U → ContDiff ℝ ∞ (profilePressure U)

def ResidualGrowthStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    Continuous (profileResidual α a U) ∧
      MemLp (fun y => (1 + ‖y‖)⁻¹ • profileResidual α a U y) 2 volume

def ResidualWeightedStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    MemLp (fun y => (1 + ‖y‖)⁻¹ • profileResidual α a U y) 2 volume

def VelocityInverseWeightStatement : Prop :=
  ∀ U : X, HasAllMoments U → MemLp (fun y => (1 + ‖y‖)⁻¹ • physField (symbolX U) y) 2 volume

def VelocityGradientSquareStatement : Prop :=
  ∀ U : X, HasAllMoments U → MemLp (fun y => ‖fderiv ℝ (physField (symbolX U)) y‖) 2 volume

def PowerSquareStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ U : X, HasAllMoments U →
    MemLp (fractionalPowerAt α (physField (symbolX U))) 2 volume

def AdvectionSquareStatement : Prop :=
  ∀ U : X, HasAllMoments U → MemLp (advectionAt (physField (symbolX U))) 2 volume

def PressureGradientSquareStatement : Prop :=
  ∀ U : X, HasAllMoments U → MemLp (gradientAt (profilePressure U)) 2 volume

def ResidualAnnulusStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ m : Space → Coef, (∀ ξ, m (-ξ) = conjVec (m ξ)) → ContDiff ℝ ∞ m →
      HasCompactSupport m → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → m ξ = 0) →
      ∫ y, inner ℝ (profileResidual α a U y) (physField m y) = 0

def ResidualNiceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ φ, IsNiceField φ → ∫ y, inner ℝ (profileResidual α a U y) (φ y) = 0

def ResidualGradientStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    ∀ q : Space → Coef, (∀ ξ, q (-ξ) = conjVec (q ξ)) → ContDiff ℝ ∞ q →
      HasCompactSupport q → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → q ξ = 0) →
      (∃ c : Space → ℂ, ∀ ξ, q ξ = c ξ • freqVec ξ) →
      ∫ y, inner ℝ (profileResidual α a U y) (physField q y) = 0

end Breakdown.FracCert

