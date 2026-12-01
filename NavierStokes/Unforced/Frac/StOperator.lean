/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.Defs
public import NavierStokes.Unforced.FreqTr.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# Statements on the fractional power operator: remainder, Fourier symbol, symmetry, covariance

## Motivation

The fractional chain replaces the Laplacian by the operator `(-Δ)^α`, written as a singular
integral (`fractionalPowerAt`). Which properties of this operator does the chain need? This
module states them as propositions, one for each lemma. It serves the analogue with fractional
dissipation of the chain from a profile to the breakdown of smooth solutions
(question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

For a field `f` the operator is `Λf(x) = c_α⁻¹ ∫ |z|^(-(3+2α)) R_f(x, z) dz`. Here
`R_f(x, z) = f(x+z) - f(x) - Df(x)z - ½ D²f(x)(z, z)` is the Taylor remainder of second order
and `c_α = ∫ |z|^(-(3+2α)) (cos z₁ - 1 + z₁²/2) dz`. Near `z = 0` the remainder is `O(|z|³)`,
and its terms `Df(x)z` and `D²f(x)(z, z)` grow like `|z|` and `|z|²`; so `1 < α < 3/2` is the
range in which the integral converges. The propositions say: the integral converges for
smooth fields that are bounded or square integrable; on Schwartz fields the operator is the
Fourier multiplier `(2π|ξ|)^(2α)`; it is symmetric for the `L²` pairing; it commutes with
rotations and translations, is homogeneous of degree `2α` under dilations, and is additive.

## Main results

The module has only definitions: ten propositions and one integrand.

* **definition** `Breakdown.RemainderBoundStatement`: if `f` is three times continuously
  differentiable and `‖D³f‖ ≤ C` on the closed ball of radius `|z|` around `x`, then
  `‖R_f(x, z)‖ ≤ C |z|³`.
* **definition** `Breakdown.NormalizerStatement`: for `1 < α < 2` the integrand of `c_α` is
  integrable and `c_α > 0`.
* **definition** `Breakdown.RemainderIntegrableStatement`: for `1 < α < 3/2`, a smooth field
  `v` that is square integrable or bounded, and every `x`, the function
  `z ↦ |z|^(-(3+2α)) R_v(x, z)` is integrable.
* **definition** `Breakdown.SymbolScalarStatement`: for `1 < α < 3/2` and every `ξ`,
  `∫ |z|^(-(3+2α)) (cos(z·ξ) - 1 + (z·ξ)²/2) dz = |ξ|^(2α) c_α` and
  `∫ |z|^(-(3+2α)) (sin(z·ξ) - z·ξ) dz = 0`; both integrands are integrable.
* **definition** `Breakdown.SymbolStatement`: for `1 < α < 3/2` and a Schwartz field `φ`, the
  Fourier transform of `Λφ` at `ξ` is `(2π|ξ|)^(2α)` times that of `φ`.
  `Breakdown.SymbolExchangeStatement` is the step before it: the factor is
  `c_α⁻¹ ∫ symbolIntegrand α ξ z dz`.
* **definition** `Breakdown.SymmetryCompactStatement`, `Breakdown.SymmetryRapidStatement`:
  `∫ ⟨Λv, φ⟩ = ∫ ⟨v, Λφ⟩` with both sides integrable, for `1 < α < 3/2`. In the first, `v` is
  smooth and square integrable or bounded, and `φ` is smooth with compact support. In the
  second, `v` is smooth with bounded derivatives up to order three and `φ` is a Schwartz
  field.
* **definition** `Breakdown.CovarianceStatement`: for every `α` and every twice continuously
  differentiable `v`: `Λ(v(l ·))(y) = l^(2α) (Λv)(l y)` for `l > 0`, `Λ(c v) = c Λv`, and `Λ`
  commutes with the action `v ↦ R v(R⁻¹ ·)` of linear isometries and with translations.
* **definition** `Breakdown.AdditivityStatement`: `Λ(v + w)(x) = Λv(x) + Λw(x)` when the two
  remainder integrands at `x` are integrable and `v`, `w` are twice continuously
  differentiable at `x`.
* **definition** `Breakdown.symbolIntegrand`: the function
  `|z|^(-(3+2α)) (e^(2πi z·ξ) - 1 - 2πi z·ξ + 2π² (z·ξ)²)` of `z`.

## Relations

The operator `Breakdown.fractionalPowerAt`, the remainder `Breakdown.secondOrderRemainder`
and the constant `Breakdown.fractionalNormalizer` are defined in
`NavierStokes.Unforced.Frac.Defs`. The propositions are proved in the modules
`NavierStokes.Unforced.Frac.OpRemainder`, `NavierStokes.Unforced.Frac.OpNormalizer`,
`NavierStokes.Unforced.Frac.OpIntegrable`, `NavierStokes.Unforced.Frac.OpSymbolScalar`,
`NavierStokes.Unforced.Frac.OpSymbolExchange`, `NavierStokes.Unforced.Frac.OpSymbol`,
`NavierStokes.Unforced.Frac.OpSymmetry`, `NavierStokes.Unforced.Frac.OpSymmetryRapid` and
`NavierStokes.Unforced.Frac.OpCovariance`; `NavierStokes.Unforced.Frac.OpExports` collects
them. The modules `Frac.Space*` (the statement on `ℝ³`) and `Frac.Torus*` use them.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves all ten
propositions without further hypotheses, in the modules named above.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown

def RemainderBoundStatement : Prop :=
  ∀ f : Space → Space, ContDiff ℝ 3 f → ∀ x z : Space, ∀ C : ℝ,
    (∀ y ∈ Metric.closedBall x ‖z‖, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C) →
    ‖secondOrderRemainder f x z‖ ≤ C * ‖z‖ ^ 3

def NormalizerStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 →
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2)) ∧
      0 < fractionalNormalizer α

def RemainderIntegrableStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v : Space → Space, ContDiff ℝ ∞ v →
    (MemLp v 2 volume ∨ ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C) →
    ∀ x, Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z)

def SymbolScalarStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ ξ : Space,
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2)) ∧
    ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2) =
      ‖ξ‖ ^ (2 * α) * fractionalNormalizer α ∧
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)) ∧
    ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ξ) - inner ℝ z ξ) = 0

def symbolIntegrand (α : ℝ) (ξ z : Space) : ℂ :=
  ((‖z‖ ^ (-(3 + 2 * α)) : ℝ) : ℂ) *
    (Complex.exp (((2 * π * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) - 1
      - ((2 * π * inner ℝ z ξ : ℝ) : ℂ) * Complex.I + ((2 * π ^ 2 * (inner ℝ z ξ) ^ 2 : ℝ) : ℂ))

def SymbolExchangeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ φ : SchwartzMap Space Space, ∀ ξ : Space,
    FourierTransform.fourier (fun x => Freq.complexifyVec (fractionalPowerAt α φ x)) ξ =
      (((fractionalNormalizer α)⁻¹ : ℝ) : ℂ) • (∫ z : Space, symbolIntegrand α ξ z) •
        FourierTransform.fourier (fun x => Freq.complexifyVec (φ x)) ξ

def SymbolStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ φ : SchwartzMap Space Space, ∀ ξ : Space,
    FourierTransform.fourier (fun x => Freq.complexifyVec (fractionalPowerAt α φ x)) ξ =
      (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ) •
        FourierTransform.fourier (fun x => Freq.complexifyVec (φ x)) ξ

def SymmetryCompactStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v φ : Space → Space, ContDiff ℝ ∞ v →
    (MemLp v 2 volume ∨ ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C) → ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => inner ℝ (fractionalPowerAt α v x) (φ x)) ∧
      Integrable (fun x => inner ℝ (v x) (fractionalPowerAt α φ x)) ∧
      ∫ x, inner ℝ (fractionalPowerAt α v x) (φ x) = ∫ x, inner ℝ (v x) (fractionalPowerAt α φ x)

def SymmetryRapidStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v : Space → Space, ContDiff ℝ ∞ v →
    (∀ j ≤ 3, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j v y‖ ≤ C) → ∀ φ : SchwartzMap Space Space,
    Integrable (fun x => inner ℝ (fractionalPowerAt α v x) (φ x)) ∧
      Integrable (fun x => inner ℝ (v x) (fractionalPowerAt α φ x)) ∧
      ∫ x, inner ℝ (fractionalPowerAt α v x) (φ x) = ∫ x, inner ℝ (v x) (fractionalPowerAt α φ x)

def CovarianceStatement : Prop :=
  ∀ α : ℝ, ∀ v : Space → Space, ContDiff ℝ 2 v →
    (∀ (l : ℝ), 0 < l → ∀ y, fractionalPowerAt α (fun x => v (l • x)) y =
      l ^ (2 * α) • fractionalPowerAt α v (l • y)) ∧
    (∀ c : ℝ, ∀ y, fractionalPowerAt α (fun x => c • v x) y = c • fractionalPowerAt α v y) ∧
    (∀ R : Space ≃ₗᵢ[ℝ] Space, ∀ y, fractionalPowerAt α (fun x => R (v (R.symm x))) y =
      R (fractionalPowerAt α v (R.symm y))) ∧
    (∀ c y : Space, fractionalPowerAt α (fun x => v (x + c)) y = fractionalPowerAt α v (y + c))

def AdditivityStatement : Prop :=
  ∀ α : ℝ, ∀ v w : Space → Space, ∀ x : Space,
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z) →
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder w x z) →
    DifferentiableAt ℝ v x → DifferentiableAt ℝ w x → ContDiffAt ℝ 2 v x → ContDiffAt ℝ 2 w x →
    fractionalPowerAt α (v + w) x = fractionalPowerAt α v x + fractionalPowerAt α w x

end Breakdown
