/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.ForwardDifference
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.WeakDerivative
import PDE.Analysis.MeasureTheory.LpNorm
import PDE.FDeriv.ForwardDifference

/-!
# Forward differences keep `Lᵖ` membership, continuity and smoothness

## Motivation

The function `D_h f = h⁻¹ (f(· + h eₗ) - f)` is the forward difference of `f`. Which properties
of `f` does it keep? Hou, Wang and Yang use "`‖B_h‖_{L^∞} + ‖∇B_h‖_{L² ∩ L³} ≤ C_b`" for the
forward difference `B_h` of a smooth field (arXiv:2509.25116v3, p. 11), which needs the
membership of `D_h f` and the derivative of `D_h f`.

## The idea

A translate of a function in `Lᵖ` is in `Lᵖ`, and translation commutes with derivatives.

## Main results

* `memLp_forwardDifference`, `continuous_forwardDifference`, `contDiff_forwardDifference` (all
  dimensions, all functions with the property, all steps): forward differences keep `Lᵖ`
  membership, continuity and smoothness.
* `partialDeriv_forwardDifference` (all differentiable functions): `∂ⱼ(D_h f) = D_h(∂ⱼf)`.

## Relations

This module is staged for `PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.ForwardDifference` of
PDEAtlas, which it imports and which has `forwardDifference_congr_ae` and
`lpNorm_forwardDifference_le`. Uses `PDE.partialDeriv_smul_comp_add_sub`.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Sobolev

namespace SobolevSpace.GraphSpace.DifferenceQuotient

variable {n : ℕ}

/-- Forward differences of functions in `Lᵖ` are in `Lᵖ`. -/
theorem memLp_forwardDifference {p : ℝ≥0∞} {f : ℝ^n → ℝ} (hf : MemLp f p volume) (l : Fin n)
    (h : ℝ) : MemLp (forwardDifference l h f) p volume :=
  ((hf.comp_measurePreserving (measurePreserving_add_right volume (coordinateStep l h))).sub
    hf).const_mul h⁻¹

/-- Forward differences of continuous functions are continuous. -/
theorem continuous_forwardDifference {f : ℝ^n → ℝ} (hf : Continuous f) (l : Fin n) (h : ℝ) :
    Continuous (forwardDifference l h f) := by
  change Continuous fun x ↦ h⁻¹ * (f (x + coordinateStep l h) - f x)
  exact continuous_const.mul ((hf.comp (continuous_id.add continuous_const)).sub hf)

/-- Forward differences of functions of class `Cᵐ` are of class `Cᵐ`. -/
theorem contDiff_forwardDifference {f : ℝ^n → ℝ} {m : WithTop ℕ∞} (hf : ContDiff ℝ m f)
    (l : Fin n) (h : ℝ) : ContDiff ℝ m (forwardDifference l h f) := by
  change ContDiff ℝ m fun x ↦ h⁻¹ * (f (x + coordinateStep l h) - f x)
  exact contDiff_const.mul ((hf.comp (contDiff_id.add contDiff_const)).sub hf)

/-- Partial derivatives commute with forward differences of differentiable functions:
`∂ⱼ(D_h f) = D_h(∂ⱼf)`. -/
theorem partialDeriv_forwardDifference {f : ℝ^n → ℝ} (hf : Differentiable ℝ f) (j l : Fin n)
    (h : ℝ) (y : ℝ^n) :
    ∂[j] (forwardDifference l h f) y = forwardDifference l h (fun x ↦ ∂[j] f x) y := by
  change ∂[j] (fun x ↦ h⁻¹ • (f (x + coordinateStep l h) - f x)) y = _
  rw [PDE.partialDeriv_smul_comp_add_sub hf]
  rfl

end SobolevSpace.GraphSpace.DifferenceQuotient
