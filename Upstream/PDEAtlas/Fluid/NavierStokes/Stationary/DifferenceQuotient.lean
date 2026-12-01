/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.DifferenceQuotient
public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.WeakDerivative
import PDE.Analysis.MeasureTheory.LpNorm
import PDE.Spaces.Sobolev.Calculus.Differentiation.Representative

/-!
# Difference quotients of `H¹` velocity fields: the gradient and the translate

## Motivation

To prove that a weak solution `u ∈ H¹(ℝⁿ)ⁿ` is in `H²`, one bounds the difference quotients
`V = D_h u = h⁻¹ (u(· + h eₗ) - u)` in `H¹` uniformly in `h`. PDEAtlas has `V` as a field of
`H¹`, divergence free, with `‖V‖_{L²} ≤ ‖∂ₗu‖_{L²}`
(`NavierStokes.Stationary.differenceQuotient`). What else does the argument of Hou, Wang and
Yang need (arXiv:2509.25116v3, p. 11)? The gradient of `V` as functions, and the translate
`τ_h u` as a field of `H¹`.

## The idea

The scalar difference quotient commutes with the coordinates of the `H¹` graph, so the entries
of the weak gradient of `V` are forward differences. The translate is `u + h D_h u`.

## Main results

* `gradientRepresentative_differenceQuotient_ae` (all fields): the entries of the weak gradient
  of `D_h u` are the forward differences of those of `u`, almost everywhere.
* `gradientRepresentative_ae_eq_partialDeriv` (all `C¹` fields that are members of the class of
  a field of `H¹(ℝⁿ)ⁿ`): the weak gradient is the classical gradient, almost everywhere.
* `representative_add_smul_differenceQuotient_ae` (all fields, all `h`): the translate
  `τ_h u = u(· + h eₗ)` is the field `u + h D_h u` of `H¹`, almost everywhere, and
  `divergenceCLM_add_smul_differenceQuotient`: it is divergence free when `u` is.

## Relations

This module is staged for `PDE.Fluid.NavierStokes.Stationary.DifferenceQuotient` of PDEAtlas,
which it imports and which has `differenceQuotient`, `gradientCLM_differenceQuotient`,
`divergenceCLM_differenceQuotient`, `representative_differenceQuotient_ae` and
`integral_sq_representative_differenceQuotient_le`. Uses `differenceQuotientLp_apply_ae`,
`representative_add_ae`, `representative_smul_ae` and
`SobolevSpace.GraphSpace.wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn`.
`gradientRepresentative_ae_eq_partialDeriv` is the general form of
`gradientRepresentative_testFieldH1_ae` of PDEAtlas, which is the case of a test field.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))

/-- The entries of the weak gradient of `D_h u` are the forward differences of the entries of
the weak gradient of `u`, almost everywhere: `∂ⱼ(D_h u)ᵢ = D_h(∂ⱼuᵢ)`. -/
theorem gradientRepresentative_differenceQuotient_ae (l : Fin n) (h : ℝ) (w : H)
    (i j : Fin n) :
    (fun y ↦ gradientRepresentative (differenceQuotient l h w) y i j) =ᵐ[volume]
      forwardDifference l h fun y ↦ gradientRepresentative w y i j := by
  have h1 := differenceQuotientLp_apply_ae 2 l h (gradientCLM w i j)
  rw [← gradientCLM_differenceQuotient] at h1
  exact h1

/-- **The weak gradient of the class of a `C¹` field is its classical gradient.** If a `C¹`
field `f` on `ℝⁿ` is a member of the class of `w ∈ H¹(ℝⁿ)ⁿ`, then the chosen representative of
the weak derivative `∂ⱼwᵢ` is the classical partial derivative `∂ⱼfᵢ` almost everywhere. A weak
derivative is unique, and the classical derivative of a `C¹` function is a weak derivative. -/
theorem gradientRepresentative_ae_eq_partialDeriv {f : ℝ^n → ℝ^n} (hf : ContDiff ℝ 1 f)
    {w : H} (hfw : f =ᵐ[volume] representative w) (i j : Fin n) :
    (fun y ↦ gradientRepresentative w y i j) =ᵐ[volume] ∂[j] (fun z ↦ f z i) := by
  have hc : ContDiff ℝ 1 fun z ↦ f z i :=
    (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).contDiff.comp hf
  have hbase : baseRepresentative (w i) =ᵐ[volume] fun z ↦ f z i := by
    filter_upwards [hfw] with x hx
    exact (congrArg (fun v : ℝ^n ↦ v i) hx).symm
  have hbase' : baseRepresentative (w i) =ᵐ[domainMeasure n Set.univ] fun z ↦ f z i := by
    simpa only [domainMeasure, Measure.restrict_univ] using hbase
  have hw := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn isOpen_univ (w i) hc.contDiffOn
    hbase' j
  simp only [domainMeasure, Measure.restrict_univ] at hw
  exact hw

/-- The translate of a divergence-free field, written `u + h D_h u`, is divergence free. -/
theorem divergenceCLM_add_smul_differenceQuotient (l : Fin n) (h : ℝ) {w : H}
    (hw : divergenceCLM w = 0) : divergenceCLM (w + h • differenceQuotient l h w) = 0 := by
  rw [map_add, map_smul, hw, divergenceCLM_differenceQuotient l h hw, smul_zero, add_zero]

/-- **The translate as a field of `H¹`**: the components of `u + h D_h u` are the translates
`uⱼ(· + h eₗ)` of the components of `u`, almost everywhere. This is `τ_h u = u + h D_h u`. -/
theorem representative_add_smul_differenceQuotient_ae (l : Fin n) (h : ℝ) (w : H) (j : Fin n) :
    (fun y ↦ representative (w + h • differenceQuotient l h w) y j) =ᵐ[volume]
      fun y ↦ representative w (y + coordinateStep l h) j := by
  by_cases hh : h = 0
  · subst hh
    rw [zero_smul, add_zero]
    exact .of_forall fun y ↦ by
      beta_reduce
      rw [coordinateStep, zero_smul, add_zero]
  · filter_upwards [representative_add_ae w (h • differenceQuotient l h w),
      representative_smul_ae h (differenceQuotient l h w),
      representative_differenceQuotient_ae l h w j] with y h1 h2 h3
    have h3' : representative (differenceQuotient l h w) y j =
        h⁻¹ * (representative w (y + coordinateStep l h) j - representative w y j) := h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3',
      ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    ring

end NavierStokes.Stationary
