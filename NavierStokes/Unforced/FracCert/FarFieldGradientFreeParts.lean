/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.DecayFixedPointParts
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the two parts of the orthogonality of the far field to gradients

## Motivation

The far field operator applied to the square of the profile is orthogonal to gradient
fields. The proof has two parts, which this module states as propositions. It serves the
analogue with fractional dissipation of the step "a weak profile is a profile"
(question `unforced`).

## The idea

`T F = -∫₀^∞ Φ_τ dτ` with `Φ_τ` the field `heatDivConv α (1 - e^(-τ)) F`, rescaled by
`e^(-τ)` and turned by the angle `aτ`. The first part exchanges the integral in `τ` with
the pairing against a test field. The second part says that for one time the rescaled and
turned field pairs to zero with every gradient field whose symbol is smooth with compact
support.

## Main results

The module has only definitions: two propositions.

* **definition** `Breakdown.FracCert.FarFieldTimeSplitStatement`: for `1 < α < 5/4`, a
  bounded continuous tensor `F` and a continuous integrable field `g`,
  `∫ farFieldOp α a F · g = -∫₀^∞ (∫ Φ_τ · g) dτ`.
* **definition** `Breakdown.FracCert.HeatDivGradientFreeStatement`: for `α > 1`, `t > 0`,
  `μ > 0`, a linear isometry `R`, a bounded continuous tensor `F` and a smooth `q` of
  compact support of the form `q(ξ) = c(ξ) ξ`,
  `∫ pushForward R (scaleField α μ (heatDivConv α t F)) · physField q = 0`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.DecayFixedPointParts`. Both propositions
are proved in `NavierStokes.Unforced.FracCert.FarFieldGradientFree`, from
`Breakdown.FracCert.KernelDecayStatement`, and combined into
`Breakdown.FracCert.farFieldGradientFree`.

## What stays open

Nothing is proved here: the module has definitions only.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def FarFieldTimeSplitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (F : Space → Fin 3 → Fin 3 → ℝ) (B : ℝ), Continuous F →
    (∀ y, ‖F y‖ ≤ B) → ∀ g : Space → Space, Continuous g → Integrable g →
      ∫ y, inner ℝ (farFieldOp α a F y) (g y) =
        -∫ τ in Ioi (0 : ℝ), ∫ y, inner ℝ (pushForward (axialRotation (a * τ))
          (scaleField α (Real.exp (-τ)) (heatDivConv α (1 - Real.exp (-τ)) F)) y) (g y)

def HeatDivGradientFreeStatement : Prop :=
  ∀ α : ℝ, 1 < α → ∀ t μ : ℝ, 0 < t → 0 < μ → ∀ (R : Space ≃ₗᵢ[ℝ] Space)
    (F : Space → Fin 3 → Fin 3 → ℝ) (B : ℝ), Continuous F → (∀ y, ‖F y‖ ≤ B) →
    ∀ q : Space → Coef, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∃ c : Space → ℂ, ∀ ξ, q ξ = c ξ • freqVec ξ) →
      ∫ y, inner ℝ (pushForward R (scaleField α μ (heatDivConv α t F)) y) (physField q y) = 0

end Breakdown.FracCert
