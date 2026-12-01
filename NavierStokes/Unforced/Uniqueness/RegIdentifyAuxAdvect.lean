/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct
public import PDE.Analysis.Complex.Definitions

/-!
# The advection term of a physical field is the physical field of the advection symbol

## Motivation

The nonlinear term is defined on the Fourier side as a sum of convolutions. Is it the Fourier
transform of `(u · ∇)u` for the physical field `u`? This module proves it. It serves the
identification of the Fourier solution with the mild solution, in the regularity step of the chain
from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

Let `f` be a measurable solenoidal symbol with every `Hᵐ` norm finite, and `u` the real part of
its inverse Fourier transform. Then `f` is integrable against every weight `(1 + |ξ|)ᵏ`. The
derivative `∂ⱼuᵢ` has the symbol `2πi ξⱼ fᵢ`, and the product of two inverse Fourier integrals
is the inverse Fourier integral of the convolution of the symbols. Summing over `j` gives
`(u · ∇)u` on one side and the advection symbol on the other.

## Main results

* **general lemma** `Breakdown.SmoothFlow.memLp_weight_of_hsNormSq`: a measurable symbol with every
  `Hᵐ` norm finite is integrable for the measure `(1 + |ξ|)ᵏ dξ`, for every `k`.
* **all** `Breakdown.SmoothFlow.advectionAt_physField_eq`: for a measurable solenoidal symbol `f`
  with every `Hᵐ` norm finite, the function `x ↦ (u · ∇)u(x)`, with `u` the physical field of
  `f`, is the physical field of the advection symbol of `f`.

## Relations

Uses the product formulas of `NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct`. The second
theorem is used by `NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin` and by
`NavierStokes.Unforced.Frac.RegPowerBilinPhys`.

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

/-- A measurable symbol with every `Hᵐ` norm finite is integrable for the measure `(1 + |ξ|)ᵏ dξ`,
for every `k`. -/
theorem memLp_weight_of_hsNormSq {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hf : ∀ m, hsNormSq m f < ⊤) (k : ℕ) : MemLp f 1 (weightL1Measure k) := by
  obtain ⟨C, hC⟩ := weightedFreqL1_le k
  rw [memLp_weight_iff hm]
  refine lt_of_le_of_lt (hC f) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf (k + 2)).ne

/-- For a measurable solenoidal symbol `f` with every `Hᵐ` norm finite, `advectionAt (physField f) x
= physField (advectionSymbol f) x` for every `x`. In words, the advection term `(u · ∇)u` of the
physical field `u` of `f` is the physical field of the advection symbol of `f`. -/
theorem advectionAt_physField_eq {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) :
    (fun x => advectionAt (physField f) x) = physField (advectionSymbol f) :=
  funext fun x => advectionAt_physField (memLp_weight_of_hsNormSq hm hf) hs x


end Breakdown.SmoothFlow
