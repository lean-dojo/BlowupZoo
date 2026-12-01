/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the calculus of Fourier coefficients on the torus

The mild equation on the torus is written on Fourier coefficients, while a smooth solution is a
function of `x`, and eight propositions state the rules that connect the two. For example
`Breakdown.Periodic.CoefDeriv` says that for a periodic `C¹` field `f` the coefficients of `∂ᵢf` are
`2πi kᵢ` times those of `f`. `Breakdown.Periodic.TrigHs` bounds the `L⁶` norm of a trigonometric
polynomial on the cell by `C (∑ₖ weight k ‖c k‖²)^(1/2)`. `NavierStokes.Unforced.Torus.VarConst`
takes the first seven as hypotheses, and `NavierStokes.Unforced.Torus.ShellTorus` uses `TrigHs`.

## Motivation

The mild equation on the torus is written on Fourier coefficients, and the smooth solutions
are functions of `x`. Which rules connect the two? This module states them as propositions
(question `unforced`). They serve the last step of the chain `torus`, where a smooth periodic
solution is shown to be a mild solution.

## The idea

The coefficient `freqTrCoef f k` is the integral of `f` against the character
`exp (-2πi k·x)` over the cell. For periodic fields, integration by parts turns derivatives
into multiplication by `2πi kⱼ`, the Laplacian (the sum of second partial derivatives) into
multiplication by `-4π² |k|²`, and a gradient into a multiple of the vector `k`. For a smooth
periodic divergence-free field the series converges absolutely to the field, and the
coefficients of the advection term are the convolution `advCoef`. For a field smooth in time the
coefficients are differentiable in time. `TrigHs` is the Sobolev inequality between the `L⁶`
norm of a trigonometric polynomial on the cell and the weighted `ℓ²` norm of its coefficients.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.CoefDeriv`: for `f` of class `C¹` and periodic, the
  coefficients of `∂ᵢf` are `2πi kᵢ` times those of `f`.
* **definition** `Breakdown.Periodic.CoefSumSecondPartials`,
  `Breakdown.Periodic.CoefGradient`: the same for the sum of second partial derivatives of a
  `C²` field and for the gradient of a `C¹` function.
* **definition** `Breakdown.Periodic.FreqTrSeriesSpec`: for `f` smooth, periodic and
  divergence free, `coeff (toV f) k = freqTrCoef f k`, the coefficients are absolutely
  summable, and the series converges to `f` at every point.
* **definition** `Breakdown.Periodic.CoefAdvection`: for such `f`, the coefficients of
  `(f·∇)f` are `advCoef (toV f) (toV f)`.
* **definition** `Breakdown.Periodic.CoefTimeDeriv`: for `u` smooth on `[0, ∞) × ℝ³` and
  periodic, each coefficient is continuous on `[0, ∞)` and differentiable for `t > 0`, with
  derivative the coefficient of `∂ₜu`.
* **definition** `Breakdown.Periodic.ToVContinuous`: for such `u` that is divergence free,
  `t ↦ toV (u t)` is continuous on `[0, ∞)`.
* **definition** `Breakdown.Periodic.TrigHs`: there is `C > 0` such that for every finite set
  `s` of modes, `‖∑_{k ∈ s} e^{2πi k·x} c k‖_{L⁶(cell)} ≤ C (∑_{k ∈ s} weight k ‖c k‖²)^(1/2)`.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Torus.StatementsSmooth`. The
propositions are proved by `Breakdown.Periodic.coefDeriv`,
`Breakdown.Periodic.coefSumSecondPartials` and `Breakdown.Periodic.coefGradient` of
`NavierStokes.Unforced.Torus.CoefCalculus`, `Breakdown.Periodic.freqTrSeriesSpec` of
`NavierStokes.Unforced.Torus.FreqTrSeries`, `Breakdown.Periodic.coefAdvection` of
`NavierStokes.Unforced.Torus.Advection`, `Breakdown.Periodic.coefTimeDeriv` and
`Breakdown.Periodic.toVContinuous` of `NavierStokes.Unforced.Torus.TimeCoef`, and
`Breakdown.Periodic.trigHs` of `NavierStokes.Unforced.Torus.TrigHs`.
`NavierStokes.Unforced.Torus.VarConst` takes the first seven as hypotheses.

## What stays open

The module proves nothing. Each proposition is proved in the module named above; some of
those proofs take other propositions of this list as hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- The proposition that for a periodic field `f` of class `C¹` the Fourier coefficients of `∂ᵢf`
are `2πi kᵢ` times those of `f`. In symbols, `freqTrCoef (∂ᵢf) k = (2πi kᵢ) • freqTrCoef f k` for
all `i` and `k`. -/
def CoefDeriv : Prop :=
  ∀ f : Space → Space, ContDiff ℝ 1 f → IsPeriodic f → ∀ (i : Fin 3) (k : Lattice),
    freqTrCoef (fun x => fderiv ℝ f x (unitVector i)) k =
      (2 * π * Complex.I * (k i : ℂ)) • freqTrCoef f k

def CoefSumSecondPartials : Prop :=
  ∀ f : Space → Space, ContDiff ℝ 2 f → IsPeriodic f → ∀ k : Lattice,
    freqTrCoef (sumSecondPartialsAt f) k = (-(4 * π ^ 2 * ‖freq k‖ ^ 2) : ℝ) • freqTrCoef f k

def CoefGradient : Prop :=
  ∀ g : Space → ℝ, ContDiff ℝ 1 g → IsPeriodic g → ∀ k : Lattice,
    freqTrCoef (gradientAt g) k = (2 * π * Complex.I * scalarCoef g k) • latVec k

/-- The proposition that for `f` smooth, periodic and divergence free,
`coeff (toV f) k = freqTrCoef f k` and the Fourier series of `f` converges to `f`. In detail, the
norms `‖freqTrCoef f k‖` are summable and `∑ₖ e^(2πi k·x) freqTrCoef f k = f x` at every point `x`.
-/
def FreqTrSeriesSpec : Prop :=
  ∀ f : Space → Space, ContDiff ℝ ∞ f → IsPeriodic f → (∀ x, divergenceAt f x = 0) →
    (∀ k, coeff (toV f) k = freqTrCoef f k) ∧ Summable (fun k => ‖freqTrCoef f k‖) ∧
      ∀ x, HasSum (fun k => character (-k) x • freqTrCoef f k) (complexify (f x))

/-- The proposition that for `f` smooth, periodic and divergence free, the Fourier coefficients of
`(f·∇)f` are `advCoef (toV f) (toV f)`. In symbols,
`freqTrCoef (advectionAt f) k = advCoef (toV f) (toV f) k` for every `k`. -/
def CoefAdvection : Prop :=
  ∀ f : Space → Space, ContDiff ℝ ∞ f → IsPeriodic f → (∀ x, divergenceAt f x = 0) →
    ∀ k, freqTrCoef (advectionAt f) k = advCoef (toV f) (toV f) k

/-- The proposition that the Fourier coefficients of a smooth periodic `u` are continuous in time on
`[0, ∞)` and differentiable for `t > 0`. Here `u` is smooth on `[0, ∞) × ℝ³` and `u t` is periodic
for `t ≥ 0`. For each `k`, the derivative of `τ ↦ freqTrCoef (u τ) k` at `t > 0` is the coefficient
`freqTrCoef (∂ₜu(t)) k` of `∂ₜu`. -/
def CoefTimeDeriv : Prop :=
  ∀ u : ℝ → Space → Space, ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Ici 0 ×ˢ univ) →
    (∀ t ≥ 0, IsPeriodic (u t)) → ∀ k : Lattice,
      ContinuousOn (fun τ => freqTrCoef (u τ) k) (Ici 0) ∧
        ∀ t > 0, HasDerivAt (fun τ => freqTrCoef (u τ) k)
          (freqTrCoef (fun x => deriv (fun τ => u τ x) t) k) t

/-- The proposition that `t ↦ toV (u t)` is continuous on `[0, ∞)` when `u` is smooth on
`[0, ∞) × ℝ³` and `u t` is periodic and divergence free for `t ≥ 0`. -/
def ToVContinuous : Prop :=
  ∀ u : ℝ → Space → Space, ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Ici 0 ×ˢ univ) →
    (∀ t ≥ 0, IsPeriodic (u t)) → (∀ t ≥ 0, ∀ x, divergenceAt (u t) x = 0) →
      ContinuousOn (fun t => toV (u t)) (Ici 0)

/-- The proposition that there is `C > 0` with `(∫ x in cell, ‖∑ k ∈ s, e^(2πi k·x) c k‖⁶)^(1/6) ≤ C
(∑ k ∈ s, weight k ‖c k‖²)^(1/2)`. The bound is asked for every finite set `s` of lattice points and
all coefficients `c : Lattice → Coef`. -/
def TrigHs : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset Lattice) (c : Lattice → Coef),
    (∫ x in cell, ‖∑ k ∈ s, character (-k) x • c k‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
      C * (∑ k ∈ s, weight k * ‖c k‖ ^ 2) ^ (1 / 2 : ℝ)

end Breakdown.Periodic
