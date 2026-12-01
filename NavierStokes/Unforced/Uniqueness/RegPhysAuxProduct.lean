/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart2
public import PDE.Analysis.Complex.Definitions

/-!
# The advection term of the physical field of a symbol

For the physical field `u` of a symbol `f`, the advection term `(u · ∇)u` is the physical field of
the advection symbol of `f`, a sum of convolutions. `Breakdown.SmoothFlow.advectionAt_physField`
proves this at every `x` for a solenoidal symbol `f` that is integrable for every weight
`(1 + |ξ|)ᵏ`. `Breakdown.SmoothFlow.memLp_advectionSymbol` says that integrability for every weight
passes from any symbol to its advection symbol. `NavierStokes.Unforced.Uniqueness.RegPhysAux` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxAdvect` use the first, and each of the two theorems
is used by seven modules.

## Motivation

Is the advection symbol, a sum of convolutions, the Fourier transform of `(u · ∇)u` for the
physical field `u`? This module states the answer for symbols that are integrable against every
polynomial weight. It serves the regularity step of the chain from a profile to the breakdown on
`ℝ³` (question `unforced`), and the torus, fractional and certificate folders reuse it.

## The idea

For a symbol `f` that is integrable for every weight `(1 + |ξ|)ᵏ`, the advection symbol is again
integrable for every weight, since the weight is submultiplicative and the factor `ξ` costs one
power. The derivative of `u = Re 𝓕⁻¹f` in the direction `h` has the symbol `2πi (ξ · h) f`; with
`h = u(x)` this is the advection term at `x`. The inverse Fourier transform turns convolutions
into products, and the reality of `u` for a solenoidal symbol identifies the result with the
physical field of the advection symbol.

## Main results

* **general lemma** `Breakdown.SmoothFlow.memLp_advectionSymbol`: if `f` is integrable for every
  weight `(1 + |ξ|)ᵏ`, so is its advection symbol.
* **all** `Breakdown.SmoothFlow.advectionAt_physField`: for a solenoidal symbol `f` that is
  integrable for every weight and every `x`, `(u · ∇)u(x)` is the value at `x` of the physical
  field of the advection symbol of `f`, where `u` is the physical field of `f`.

## Relations

Uses `Breakdown.SmoothFlow.fderiv_physField_apply` of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv` and
`Breakdown.SmoothFlow.Internal.ConvProduct.physField_freqInner_eq` of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart2`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAux` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxAdvect`, and by
`NavierStokes.Unforced.CertTorus.BilinSymbol`, `NavierStokes.Unforced.Frac.RegPowerSolution` and
`NavierStokes.Unforced.FracCert.ResidualGradient`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- If `f` is integrable for every weight `(1 + |ξ|)ᵏ`, so is its advection symbol. -/
theorem memLp_advectionSymbol {f : Space → Coef} (hf : ∀ k, MemLp f 1 (weightL1Measure k)) (k : ℕ) :
    MemLp (advectionSymbol f) 1 (weightL1Measure k) :=
  Internal.ConvProduct.memLp_advectionSymbol_aux hf k

/-- For a solenoidal symbol `f` that is integrable for every weight `(1 + |ξ|)ᵏ`, `advectionAt
(physField f) x = physField (advectionSymbol f) x` at every `x`. So `(u · ∇)u`, for the physical
field `u` of `f`, is the physical field of the advection symbol of `f`. -/
theorem advectionAt_physField {f : Space → Coef} (hf : ∀ k, MemLp f 1 (weightL1Measure k))
    (hsol : IsSolenoidalSymbol f) (x : Space) :
    advectionAt (physField f) x = physField (advectionSymbol f) x := by
  unfold advectionAt
  rw [fderiv_physField_apply (hf 1)]
  exact Internal.ConvProduct.physField_freqInner_eq hf hsol x

end Breakdown.SmoothFlow
