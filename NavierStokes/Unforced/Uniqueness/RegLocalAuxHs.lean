/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# Two elementary facts about the Sobolev norm on the Fourier side

A symbol whose `Hᵐ` norm vanishes is zero almost everywhere, because the weight `(1 + |ξ|²)ᵐ` is
positive. This is `Breakdown.SmoothFlow.ae_eq_zero_of_hsNormSq_eq_zero`: if `f` is measurable up to
a null set and `hsNormSq m f = 0`, then `f = 0` almost everywhere.
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` uses it to see that the limit of the Picard
iteration is a fixed point, and `NavierStokes.Unforced.Frac.RegPowerLocal` uses it too.

## Motivation

The fixed point argument for local existence adds symbols and compares limits. It needs a triangle
inequality for the squared norm, and the fact that a symbol of norm zero vanishes almost
everywhere. It serves the local existence of the regularity step of the chain from a profile to
the breakdown on `ℝ³` (question `unforced`).

## The idea

Pointwise, `|f + g|² ≤ 2 |f|² + 2 |g|²`; integration against the weight `(1 + |ξ|²)ᵐ` gives the
first statement. The weight is positive, so an integral `∫ (1 + |ξ|²)ᵐ |f|² dξ` that vanishes
forces `f = 0` almost everywhere.

## Main results

* **general lemma** `Breakdown.SmoothFlow.ae_eq_zero_of_hsNormSq_eq_zero`: if `f` is measurable up
  to a null set and `‖f‖²_{Hᵐ} = 0`, then `f = 0` almost everywhere.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart3`,
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` and `NavierStokes.Unforced.Frac.RegPowerLocal`.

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

private theorem hsWeight_pos (m : ℕ) (ξ : Space) : 0 < hsWeight m ξ := by
  unfold hsWeight
  positivity

/-- If `f` is measurable up to a null set and `‖f‖²_{Hᵐ} = 0`, then `f = 0` almost everywhere. -/
theorem ae_eq_zero_of_hsNormSq_eq_zero (m : ℕ) {f : Space → Coef}
    (hf : AEStronglyMeasurable f volume) (h : hsNormSq m f = 0) : f =ᵐ[volume] 0 := by
  unfold hsNormSq at h
  rw [lintegral_eq_zero_iff' (hsIntegrand_aemeasurable m hf)] at h
  filter_upwards [h] with ξ hξ
  have hw : ENNReal.ofReal (hsWeight m ξ) ≠ 0 := by
    simpa using hsWeight_pos m ξ
  simp only [Pi.zero_apply, mul_eq_zero, hw, false_or, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at hξ
  simpa using hξ

end Breakdown.SmoothFlow
