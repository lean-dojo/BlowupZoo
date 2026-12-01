/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAux
public import PDE.Analysis.Complex.Definitions

/-!
# The physical field of a solution on the Fourier side solves the Navier–Stokes equations

The inverse Fourier transform of a solution on the Fourier side is a smooth solution of the
Navier–Stokes equations with viscosity one. `Breakdown.SmoothFlow.isSolutionOn_physField` says: for
a curve `F` that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is
solenoidal, `physField (F t)` and `physScalar (pressureSymbol (F t))` satisfy `IsSolutionOn T`.
`Breakdown.SmoothFlow.mildRegular_of_freq` in `NavierStokes.Unforced.Uniqueness.RegGlue` uses it.

## Motivation

A solution on the Fourier side is a curve of symbols. Is its inverse Fourier transform a smooth
solution of the Navier–Stokes equations with a pressure? This module proves it. It is the step of
the regularity argument that produces the classical solution, for the chain from a profile to the
breakdown on `ℝ³` (question `unforced`).

## The idea

Let `F` be continuous in every `Hᵐ`, satisfy the Duhamel formula and be solenoidal. The velocity
is `u(t) = Re 𝓕⁻¹ F(t)` and the pressure is the real part of the inverse Fourier transform of
the pressure symbol. Both are smooth in `(t, x)`. Each term of the equation is the physical
field of a symbol: `∂ₜu` of `-4π² |ξ|² F + N(F)`, the advection term of the advection symbol,
the Laplacian of `-4π² |ξ|² F`, the pressure gradient of `2πi p̂(ξ) ξ`. The momentum equation is
then an identity of symbols: `N(F)` plus the advection symbol is minus the gradient part. The
divergence vanishes because `ξ · F(t, ξ) = 0`.

## Main results

* **all** `Breakdown.SmoothFlow.isSolutionOn_physField`: for `T > 0` and a curve `F` that is
  continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is solenoidal at each
  time, the physical field of `F(t)` and the physical scalar of the pressure symbol of `F(t)`
  are smooth on `[0, T] × ℝ³`, satisfy the momentum equation with viscosity one at every point
  for `0 < t < T`, and the velocity is divergence-free for `t` in `[0, T]`.

## Relations

Composes the eight statements of `NavierStokes.Unforced.Uniqueness.RegPhysAux` with
`Breakdown.SmoothFlow.timeDerivSymbol_add_advectionSymbol`, `Breakdown.SmoothFlow.physField_add`
and `Breakdown.SmoothFlow.physField_sub` of `NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic`.
Used by `Breakdown.SmoothFlow.mildRegular_of_freq` in `NavierStokes.Unforced.Uniqueness.RegGlue`.

## What stays open

Nothing beyond the hypotheses on the curve, which the continuation argument supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- The physical field of a solution on the Fourier side is a smooth solution with viscosity one.
For `T > 0` and a curve `F` that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel
formula and is solenoidal at each time, the velocity `physField (F t)` and the pressure
`physScalar (pressureSymbol (F t))` are smooth on `[0, T] × ℝ³`, satisfy the momentum equation for
`0 < t < T`, and the velocity is divergence-free on `[0, T]`. The proof writes each term of the
momentum equation as the physical field of a symbol and reduces the equation to the identity of
symbols `Breakdown.SmoothFlow.timeDerivSymbol_add_advectionSymbol`. -/
theorem isSolutionOn_physField {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    IsSolutionOn T (fun t => physField (F t)) (fun t => physScalar (pressureSymbol (F t))) := by
  refine ⟨smooth_physField_curve hT hF hd hs, smooth_pressure_curve hT hF hd hs, ?_, ?_⟩
  · intro t ht x
    have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    obtain ⟨h1, h2, h3, h4⟩ := integrable_symbols_curve hT hF hd hs htc
    rw [(hasDerivAt_physField_curve hT hF hd hs ht x).deriv, advectionAt_physField_curve hF hs htc x,
      sumSecondPartialsAt_physField_curve hF htc x, gradientAt_pressure_curve hT hF hd hs htc x,
      ← physField_add h1 h2, ← physField_sub h3 h4]
    congr 1
    funext ξ
    exact timeDerivSymbol_add_advectionSymbol _ ξ
  · intro t ht x
    exact divergenceAt_physField_curve hF hs ht x

end Breakdown.SmoothFlow
