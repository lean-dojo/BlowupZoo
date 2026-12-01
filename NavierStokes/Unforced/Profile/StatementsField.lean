/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Realization

/-!
# Statements on fields: decay under rescaling, calculus of rescaled fields, integration by parts

The proof that a profile gives an orbit uses six properties of fields on `ℝ³` that mention no
profile, and we state them here. `Breakdown.DilateCalculus`, for example, says that the derivative,
the Laplacian and the advection term of `dilateField μ f` at `x` are `(√μ)²`, `(√μ)³` and `(√μ)³`
times those of a smooth `f` at `√μ x`. `NavierStokes.Unforced.Profile.Dilate`,
`NavierStokes.Unforced.Profile.DilateDecay` and `NavierStokes.Unforced.Profile.Parts` prove the six.

## Motivation

The proof that a profile gives an orbit is split into small modules that take each other's
results as hypotheses. This module states the six properties of fields on `ℝ³` that the
proof uses and that do not mention a profile. It serves step 1 of the chain, from a profile
to an orbit (question `unforced`). The chains space, torus, weak, cell and fractional reach
the module.

## The idea

Two statements say that the class of decay fields is closed under differences and under the
rescaling `dilateField μ f = √μ f(√μ ·)`. Two give the calculus of rescaled functions: the
derivative, the Laplacian and the advection term of a rescaled field, and the gradient of a
rescaled scalar function. Two are integrations by parts against a test field:
`∫ Δf · φ = -∫ ∇f : ∇φ` and `∫ ∇g · φ = 0`.

## Main results

The module has definitions only.

* **definition** `Breakdown.DecayFieldSub`: the difference of two decay fields is a decay
  field.
* **definition** `Breakdown.DecayFieldDilate`: for `μ > 0` the rescaling of a decay field is a
  decay field.
* **definition** `Breakdown.DilateCalculus`: for a smooth `f`, the derivative, the sum of the
  second partial derivatives and the advection term of `dilateField μ f` at `x` are `(√μ)²`,
  `(√μ)³` and `(√μ)³` times those of `f` at `√μ x`.
* **definition** `Breakdown.GradientScale`: for a smooth scalar `g`, the gradient of
  `y ↦ g(c y)` at `x` is `c` times the gradient of `g` at `c x`.
* **definition** `Breakdown.SumSecondPartialsPairing`: for a smooth `f` and a test field `φ`,
  `∫ Δf · φ = -gradientPairing f φ`.
* **definition** `Breakdown.GradientPairingZero`: for a smooth scalar `g` and a test field
  `φ`, `∫ ∇g · φ = 0`.

## Relations

The module imports `NavierStokes.Unforced.Base.Realization`, which defines
`Breakdown.IsDecayField`, `Breakdown.IsTestField` and `Breakdown.dilateField`.
`NavierStokes.Unforced.Profile.Dilate`, `NavierStokes.Unforced.Profile.DilateDecay` and
`NavierStokes.Unforced.Profile.Parts` prove the statements.

## What stays open

Nothing is claimed here: the module only states. All six statements are proved in the folder
without hypotheses.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The proposition that the difference of two decay fields is a decay field. -/
def DecayFieldSub : Prop :=
  ∀ f g : Space → Space, IsDecayField f → IsDecayField g → IsDecayField (f - g)

/-- The proposition that for `μ > 0` the rescaling `dilateField μ f` of a decay field `f` is a decay
field. -/
def DecayFieldDilate : Prop :=
  ∀ (μ : ℝ) (f : Space → Space), 0 < μ → IsDecayField f → IsDecayField (dilateField μ f)

/-- The proposition that the derivatives of `dilateField μ f` at `x` are powers of `√μ` times those
of a smooth `f` at `√μ x`. The derivative, the sum of the second partial derivatives and the
advection term carry the factors `(√μ)²`, `(√μ)³` and `(√μ)³`. -/
def DilateCalculus : Prop :=
  ∀ (μ : ℝ) (f : Space → Space), ContDiff ℝ ∞ f → ∀ x : Space,
    fderiv ℝ (dilateField μ f) x = (Real.sqrt μ ^ 2) • fderiv ℝ f (Real.sqrt μ • x) ∧
    sumSecondPartialsAt (dilateField μ f) x = (Real.sqrt μ ^ 3) • sumSecondPartialsAt f (Real.sqrt μ • x) ∧
    advectionAt (dilateField μ f) x = (Real.sqrt μ ^ 3) • advectionAt f (Real.sqrt μ • x)

/-- The proposition that for a smooth scalar `g`, the gradient of `y ↦ g(c y)` at `x` is `c` times
the gradient of `g` at `c x`. -/
def GradientScale : Prop :=
  ∀ (c : ℝ) (g : Space → ℝ), ContDiff ℝ ∞ g → ∀ x : Space,
    gradientAt (fun y => g (c • y)) x = c • gradientAt g (c • x)

/-- The proposition that for a smooth `f` and a test field `φ`, `∫ Δf · φ = -gradientPairing f φ`.
-/
def SumSecondPartialsPairing : Prop :=
  ∀ f φ : Space → Space, ContDiff ℝ ∞ f → IsTestField φ →
    ∫ x, inner ℝ (sumSecondPartialsAt f x) (φ x) = -gradientPairing f φ

/-- The proposition that for a smooth scalar `g` and a test field `φ`, `∫ ∇g · φ = 0`. -/
def GradientPairingZero : Prop :=
  ∀ (g : Space → ℝ) (φ : Space → Space), ContDiff ℝ ∞ g → IsTestField φ →
    ∫ x, inner ℝ (gradientAt g x) (φ x) = 0

end Breakdown
