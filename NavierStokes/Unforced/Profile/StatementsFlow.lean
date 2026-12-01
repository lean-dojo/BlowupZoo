/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Framework

/-!
# Statements in the abstract setting: from a mild solution to the self-similar flow

In any framework, a mild solution of the form `u(r) = D (1 - r)⁻¹ (w(s₀ - log(1 - r)))` gives the
Duhamel formula of the self-similar flow for `w`. `Breakdown.FlowOfMild` states this: if `s₀ < s`,
`u` is mild on `[0, 1 - e^{-(s - s₀)}]` and has that form there, then
`w s = F.S (s - s₀) (w s₀) + ∫ F.Ks (s - σ) (w σ) (w σ) dσ` over `[s₀, s]`. Three more statements
are here, and `NavierStokes.Unforced.Profile.FlowMild`, `NavierStokes.Unforced.Profile.FrameAlgebra`
and `NavierStokes.Unforced.Profile.ChangeOfVariables` prove the four.

## Motivation

The last part of the step from a profile to an orbit does not mention fields at all: in any
framework, a mild solution in physical time of the form `u(r) = D_{1/(1-r)} w(s₀ - log(1 - r))`
gives the Duhamel formula of the self-similar flow for `w`. This module states that fact and
the three auxiliary facts of its proof. It serves step 1 of the chain (question `unforced`).
The chains space, torus, weak, cell and fractional reach the module.

## The idea

The self-similar flow of a framework is `S(τ) = D_{e^{-τ}} G(1 - e^{-τ})`, with the bilinear
term `Ks(τ)(u, v) = D_{e^{-τ}} K(1 - e^{-τ})(u, v)`. The statement `FlowOfMild` is the change
from the time `r` in `[0, 1)` to the time `σ = s₀ - log(1 - r)`. Its proof needs a rule for
the bilinear term at rescaled arguments (`KernelDilate`), the substitution
`r = 1 - e^{-(σ - s₀)}` in an integral (`ExpChangeOfVariables`), and, for the continuity of
the embedded physical profile, the joint continuity of the dilation
(`DilateJointContinuous`).

## Main results

The module has definitions only.

* **definition** `Breakdown.FlowOfMild`: for every framework `F`, curves `w`, `u` and
  `s₀ < s`: if `u` is mild on `[0, 1 - e^{-(s - s₀)}]` and
  `u(r) = F.D (1 - r)⁻¹ (w(s₀ - log(1 - r)))` there, then
  `w s = F.S (s - s₀) (w s₀) + ∫ F.Ks (s - σ) (w σ) (w σ) dσ` over `[s₀, s]`, and the integrand
  is interval integrable.
* **definition** `Breakdown.KernelDilate`: for every framework and `a, b, τ > 0`,
  `F.D a (F.K (b τ) (F.D b⁻¹ x) (F.D b⁻¹ x)) = b⁻¹ • F.D (a b⁻¹) (F.K τ x x)`.
* **definition** `Breakdown.ExpChangeOfVariables`: for an interval integrable `g` with values
  in a Banach space, `∫ e^{-(σ - s₀)} g(1 - e^{-(σ - s₀)}) dσ` over `[s₀, s]` equals `∫ g` over
  `[0, 1 - e^{-(s - s₀)}]`.
* **definition** `Breakdown.DilateJointContinuous`: for every framework, `(μ, x) ↦ F.D μ x` is
  continuous on `(0, ∞) × X`.

## Relations

The module imports `NavierStokes.Unforced.Base.Framework`, which defines
`Breakdown.MildFramework`. `NavierStokes.Unforced.Profile.FlowMild`,
`NavierStokes.Unforced.Profile.FrameAlgebra` and
`NavierStokes.Unforced.Profile.ChangeOfVariables` prove the statements.
`NavierStokes.Unforced.Frac.PFlow` uses `Breakdown.ExpChangeOfVariables` for the fractional
analogue.

## What stays open

Nothing is claimed here: the module only states. All four statements are proved in the folder
without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The proposition that for every framework `F`, `(μ, x) ↦ F.D μ x` is continuous on `(0, ∞) × X`.
-/
def DilateJointContinuous : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X), ContinuousOn (fun p : ℝ × X => F.D p.1 p.2) (Ioi 0 ×ˢ univ)

/-- The proposition that for every framework `F` and `a, b, τ > 0`, `F.D a (F.K (b τ) (F.D b⁻¹ x)
(F.D b⁻¹ x)) = b⁻¹ • F.D (a b⁻¹) (F.K τ x x)`. -/
def KernelDilate : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (a b τ : ℝ) (x : X), 0 < a → 0 < b → 0 < τ →
    F.D a (F.K (b * τ) (F.D b⁻¹ x) (F.D b⁻¹ x)) = b⁻¹ • F.D (a * b⁻¹) (F.K τ x x)

/-- The proposition that `∫ e^{-(σ - s₀)} g(1 - e^{-(σ - s₀)}) dσ` over `[s₀, s]` equals `∫ g` over
`[0, 1 - e^{-(s - s₀)}]`, for `s₀ < s`. Here `g` has values in a Banach space and is interval
integrable on the second interval, and the proposition includes that the first integrand is interval
integrable. -/
def ExpChangeOfVariables : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) (s₀ s : ℝ), s₀ < s →
    IntervalIntegrable g volume 0 (1 - exp (-(s - s₀))) →
      IntervalIntegrable (fun σ => exp (-(σ - s₀)) • g (1 - exp (-(σ - s₀)))) volume s₀ s ∧
      ∫ σ in s₀..s, exp (-(σ - s₀)) • g (1 - exp (-(σ - s₀)))
        = ∫ r in (0 : ℝ)..(1 - exp (-(s - s₀))), g r

/-- The proposition that a mild solution of the form `u(r) = F.D (1 - r)⁻¹ (w(s₀ - log(1 - r)))`
gives the Duhamel formula of the self-similar flow for `w`. For every framework `F` and `s₀ < s`: if
`u` is mild on `[0, 1 - e^{-(s - s₀)}]` and has that form there, then
`w s = F.S (s - s₀) (w s₀) + ∫ F.Ks (s - σ) (w σ) (w σ) dσ` over `[s₀, s]`. The integrand is
interval integrable. -/
def FlowOfMild : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (w u : ℝ → X) (s₀ s : ℝ), s₀ < s →
    F.IsMildOnIcc u 0 (1 - exp (-(s - s₀))) →
    (∀ r ∈ Icc 0 (1 - exp (-(s - s₀))), u r = F.D (1 - r)⁻¹ (w (s₀ - Real.log (1 - r)))) →
      IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s₀ s ∧
      w s = F.S (s - s₀) (w s₀) + ∫ σ in s₀..s, F.Ks (s - σ) (w σ) (w σ)

end Breakdown
