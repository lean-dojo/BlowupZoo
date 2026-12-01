/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.ShellDefs
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about the shell operators and the transplantation of fields to the torus

The comparison of the linearized problems on `ℝ³` and on the torus is cut into ten propositions, on
the maps into and out of shell data and on transplanted fields, so that their proofs are
independent. For example `Breakdown.Periodic.TorusLambdaBound` says that
`‖lambdaTorus φ b μ τ ζ‖ ≤ C τ^(-3/4) ‖embedX φ‖ ‖ζ‖` for every test field `φ`, every shell scale
`(μ, b)` and `τ > 0` with `μ τ ≤ 1`. `NavierStokes.Unforced.Torus.ShellR3`,
`NavierStokes.Unforced.Torus.ShellTorus`, `NavierStokes.Unforced.Torus.Transplant`,
`NavierStokes.Unforced.Torus.TorusSeriesSmooth` and `NavierStokes.Unforced.Torus.HeatComparison`
prove them.

## Motivation

The comparison of the linearized problems on `ℝ³` and on the torus is cut into statements
about the maps into and out of shell data. This module states them (question `unforced`), so
that their proofs, in several modules of the chain `torus`, are independent of each other.

## The idea

A field `g` on `ℝ³` with support in the ball of radius `b` is transplanted to the torus by
`x ↦ g((x - center)/√μ)/√μ`, repeated with period one; `μ` is the scale of a step. The
statements say that this keeps smoothness and the divergence condition and that
`μ^(1/4)` times the transplanted field has the squared norm `∫ |∇g|² + μ ∫ |g|²` in `V`. On
both sides the bilinear term with a test field equals a map `lambda` applied to the shell
data of the other argument, with the bound `C τ^(-3/4) ‖embed φ‖ ‖ζ‖`. The last two statements
compare the heat flows: seen through shell data, the heat flow on the torus at the scale `μ`
converges to the heat flow on `ℝ³` as `μ → 0`.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.TorusSeriesSmooth`: for `f` smooth, periodic and
  divergence free, the `L²` and `L⁶` series of the coefficients of `toV f` equal `f` almost
  everywhere on the cell, and the series of `gradCoef j (toV f)` equals `∂ⱼf`.
* **definition** `Breakdown.Periodic.RestrictR3Bound`: the norms of `restrictR3 b` are bounded
  by one constant for all `b`.
* **definition** `Breakdown.Periodic.R3Factor`, `Breakdown.Periodic.R3LambdaBound`: the
  factorization `2 B_τ(embed φ, v) = lambdaR3 φ b τ (restrictR3 b v)` and the bound of
  `lambdaR3`.
* **definition** `Breakdown.Periodic.TorusFactor`, `Breakdown.Periodic.TorusLambdaBound`: the
  same on the torus, for a shell scale `(μ, b)`, with the kernel `μ^(3/4) kernel (μ τ)` and the
  field `μ^(1/4) toV (transplantField μ φ)`; the bound is for `μ τ ≤ 1`.
* **definition** `Breakdown.Periodic.TransplantSmooth`, `Breakdown.Periodic.TransplantNorm`:
  the two statements on transplanted fields described above, for smooth divergence-free `g`
  with support in the ball of radius `b` and a shell scale `(μ, b)`.
* **definition** `Breakdown.Periodic.HeatDivFreeComparison`: for `τ` in `[ε, 1/ε]` and small
  `μ`, the shell data of `μ^(-1/4) sourceOp μ τ A` and of `heatDivFree τ A` differ by at most
  `δ ‖A‖_{L^{3/2}}`, for `A` in `L²` that vanishes outside a ball.
* **definition** `Breakdown.Periodic.FreeHeatComparison`: for a test field `φ`, `τ` in
  `[0, 1/ε]` and small `μ`, the shell data of the heat flow of the transplanted field on the
  torus and of the heat flow of `embed φ` on `ℝ³` differ by at most `δ`.

## Relations

The maps are defined in `NavierStokes.Unforced.Torus.ShellDefs`. The propositions are proved by
`Breakdown.Periodic.torusSeriesSmooth`, `Breakdown.Periodic.restrictR3Bound`,
`Breakdown.Periodic.r3Factor`, `Breakdown.Periodic.r3LambdaBound`,
`Breakdown.Periodic.torusFactor`, `Breakdown.Periodic.torusLambdaBound`,
`Breakdown.Periodic.transplantSmooth`, `Breakdown.Periodic.transplantNorm`,
`Breakdown.Periodic.heatDivFreeComparison` and `Breakdown.Periodic.freeHeatComparison`.
`NavierStokes.Unforced.Torus.Main` feeds them into the chain identities, the operator bounds
and `Breakdown.Periodic.comparisonSmall`.

## What stays open

The module proves nothing. The statements hold for all test fields and all shell scales as
written; the modules that prove them take properties of the realization on `ℝ³` as hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- The proposition that the Fourier series of `toV f` gives back `f` on the cell, for `f` smooth,
periodic and divergence free. For such `f`, `torusSeries 2 (coeff (toV f))` and
`torusSeries 6 (coeff (toV f))` equal `f` almost everywhere on the cell, and
`torusSeries 2 (gradCoef j (toV f))` equals `∂ⱼf` almost everywhere on the cell for each `j`. -/
def TorusSeriesSmooth : Prop :=
  ∀ f : Space → Space, ContDiff ℝ ∞ f → IsPeriodic f → (∀ x, divergenceAt f x = 0) →
    (torusSeries 2 (coeff (toV f)) : Space → Coef) =ᵐ[volume.restrict cell] (fun x => complexify (f x)) ∧
    (torusSeries 6 (coeff (toV f)) : Space → Coef) =ᵐ[volume.restrict cell] (fun x => complexify (f x)) ∧
    ∀ j, (torusSeries 2 (gradCoef j (toV f)) : Space → Coef) =ᵐ[volume.restrict cell]
      (fun x => complexify (fderiv ℝ f x (unitVector j)))

/-- The proposition that there is `C ≥ 0` with `‖restrictR3 b‖ ≤ C` for all `b`. Here `restrictR3 b`
is the map from `Freq.X` to shell data, the partial derivatives and the velocity cut to the ball of
radius `b`. -/
def RestrictR3Bound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, ‖restrictR3 b‖ ≤ C

def R3Factor : Prop :=
  ∀ (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ), tsupport φ ⊆ Metric.closedBall 0 b →
    ∀ τ : ℝ, 0 < τ → ∀ v : Freq.X,
      (2 : ℝ) • Freq.bilinX τ (Freq.embedX φ) v = lambdaR3 φ hφ b τ (restrictR3 b v)

def R3LambdaBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ → ∀ ζ : ShellData,
    ‖lambdaR3 φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖

def TorusFactor : Prop :=
  ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ : ℝ), IsShellScale μ b →
    tsupport φ ⊆ Metric.closedBall 0 b → ∀ τ : ℝ, 0 < τ → ∀ z : V,
      (2 * μ ^ (3 / 4 : ℝ)) • kernel (μ * τ) ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ φ)) z =
        lambdaTorus φ hφ b μ τ (restrictTorus μ b z)

def TorusLambdaBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ τ : ℝ), IsShellScale μ b →
    0 < τ → μ * τ ≤ 1 → ∀ ζ : ShellData,
      ‖lambdaTorus φ hφ b μ τ ζ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖

def TransplantNorm : Prop :=
  ∀ (g : Space → Space) (μ b : ℝ), ContDiff ℝ ∞ g → (∀ x, divergenceAt g x = 0) → IsShellScale μ b →
    tsupport g ⊆ Metric.closedBall 0 b →
      ‖(μ ^ (1 / 4 : ℝ)) • toV (transplantField μ g)‖ ^ 2 =
        (∫ y, ∑ i : Fin 3, ‖fderiv ℝ g y (unitVector i)‖ ^ 2) + μ * ∫ y, ‖g y‖ ^ 2

def TransplantSmooth : Prop :=
  ∀ (g : Space → Space) (μ b : ℝ), ContDiff ℝ ∞ g → (∀ x, divergenceAt g x = 0) → IsShellScale μ b →
    tsupport g ⊆ Metric.closedBall 0 b →
      ContDiff ℝ ∞ (transplantField μ g) ∧ IsPeriodic (transplantField μ g) ∧
        (∀ x, divergenceAt (transplantField μ g) x = 0) ∧
        ∀ x, dist x center ≤ 1 / 4 → transplantField μ g x = (Real.sqrt μ)⁻¹ • g ((Real.sqrt μ)⁻¹ • (x - center))

/-- The proposition that, seen through shell data, the source operator on the torus at a small scale
`μ` is close to `Freq.heatDivFree` on `ℝ³`. For `b`, `b'`, `ε`, `δ > 0` there is `μ₀ > 0` such that
for `0 < μ < μ₀`, `τ` in `[ε, 1/ε]` and `A` in `L²` that vanishes almost everywhere outside the ball
of radius `b'`, `‖restrictTorus μ b (μ^(-1/4) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ
A)‖ ≤ δ ‖A‖`, with the norm of `A` in `L^(3/2)` on the right. -/
def HeatDivFreeComparison : Prop :=
  ∀ b b' ε δ : ℝ, 0 < b → 0 < b' → 0 < ε → 0 < δ → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ →
    ∀ τ ∈ Icc ε ε⁻¹, ∀ A : Freq.L2R, (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
      ‖restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ A)‖ ≤
        δ * (eLpNorm (A : Space → Space) (3 / 2) volume).toReal

/-- The proposition that, seen through shell data, the heat flow of a transplanted test field on the
torus is close to the heat flow of the field on `ℝ³`. For a test field `φ` and `b`, `ε`, `δ > 0`
there is `μ₀ > 0` such that for `0 < μ < μ₀` and `τ` in `[0, 1/ε]`, `‖restrictTorus μ b (μ^(1/4) •
heat (μ * τ) (toV (transplantField μ φ))) - restrictR3 b (Freq.heatX τ (Freq.embedX φ))‖ ≤ δ`. -/
def FreeHeatComparison : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ b ε δ : ℝ, 0 < b → 0 < ε → 0 < δ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ → ∀ τ ∈ Icc 0 ε⁻¹,
      ‖restrictTorus μ b ((μ ^ (1 / 4 : ℝ)) • heat (μ * τ) (toV (transplantField μ φ))) -
        restrictR3 b (Freq.heatX τ (Freq.embedX φ))‖ ≤ δ

end Breakdown.Periodic
