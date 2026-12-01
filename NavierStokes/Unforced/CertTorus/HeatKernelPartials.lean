/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatements

/-!
# The first and the third derivatives of the heat kernel

The explicit expressions in the definition of the Leray kernel are derivatives of the heat kernel
`G_τ`: `∂ₖ G_τ = -x_k/(2τ) G_τ`, and `heatKernelThird i j k τ` is the derivative in the direction
`eᵢ` of `(z_j z_k/(4τ²) - δⱼₖ/(2τ)) G_τ(z)`. `Breakdown.FarField.heatKernelPartials_holds` proves
both formulas, the proposition `HeatKernelPartials`, for every `τ > 0` and every `x`.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it as a hypothesis of
`Breakdown.FarField.lerayKernelC1_of_heat`, `Breakdown.FarField.lerayKernelDivFree_of_c1`,
`Breakdown.FarField.heatConvTest_of_heat` and `Breakdown.FarField.kernelContraction_of_heat`.

## Motivation

The Leray kernel is defined with the explicit expressions `-x_k/(2τ) G_τ` and
`heatKernelThird i j k`. To integrate by parts against it one needs that these are derivatives
of the heat kernel `G_τ`. This module proves it: the proposition `HeatKernelPartials`. It
serves the integral equation of an orbit in the proof that a weak profile gives a profile, on
the way from a cell system to the statement on the torus (question `unforced`).

## The idea

The heat kernel is a constant times `e^{-|x|²/(4τ)}`, and the derivative of `|x|²` in the
direction `e_k` is `2x_k`. So `∂ₖ G_τ = -x_k/(2τ) G_τ`. The second derivative `∂ⱼ∂ₖ G_τ` is
`(x_j x_k/(4τ²) - δⱼₖ/(2τ)) G_τ`. Differentiating this product once more in the direction `eᵢ`
gives the expression `heatKernelThird i j k τ x`.

## Main results

* **general lemma** `Breakdown.FarField.heatKernelPartials_holds`: the proposition
  `HeatKernelPartials`. For `τ > 0` and every `x`, the heat kernel has at `x` the derivative
  `v ↦ Σₖ (-x_k/(2τ) G_τ(x)) v_k`, and the derivative in the direction `eᵢ` of
  `z ↦ (z_j z_k/(4τ²) - δⱼₖ/(2τ)) G_τ(z)` at `x` is `heatKernelThird i j k τ x`.
* **general lemma** `Breakdown.FarField.Internal.HeatPartials.hasFDerivAt_heat`: the first
  statement.
* **general lemma** `Breakdown.FarField.Internal.HeatPartials.fderiv_weighted_unitVector`: the
  derivative of the product in the second statement, by the product rule.
* **general lemma** `Breakdown.FarField.Internal.HeatPartials.hasFDerivAt_normSq`: the derivative of
  `z ↦ ‖z‖²` at `x` is `v ↦ Σₖ 2x_k v_k`.

There are 3 further lemmas: the formula of the kernel and two on coordinates.

## Relations

`Breakdown.FarField.HeatKernelPartials` is defined in
`NavierStokes.Unforced.CertTorus.KernelStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, as a hypothesis of
`Breakdown.FarField.lerayKernelC1_of_heat`, `Breakdown.FarField.lerayKernelDivFree_of_c1`,
`Breakdown.FarField.heatConvTest_of_heat` and `Breakdown.FarField.kernelContraction_of_heat`.

## What stays open

Nothing: the two formulas are proved at every point, for every `τ > 0`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

namespace Internal.HeatPartials

/-- The derivative of `z ↦ ‖z‖²` at `x` is `v ↦ Σₖ 2x_k v_k`. -/
theorem hasFDerivAt_normSq (x : Space) :
    HasFDerivAt (fun z : Space => ‖z‖ ^ 2)
      (∑ k : Fin 3, (2 * x k) • (EuclideanSpace.proj k : Space →L[ℝ] ℝ)) x := by
  refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Fin.sum_univ_three, PiLp.inner_apply]
  ring

theorem heatKernel_eq (τ : ℝ) (z : Space) :
    heatKernel τ z = (4 * π * τ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) * (1 / (4 * τ))) := by
  simp only [heatKernel, mul_one_div]

/-- For `τ > 0` the heat kernel `G_τ = heatKernel τ` has at `x` the derivative
`v ↦ Σₖ (-x_k/(2τ) G_τ(x)) v_k`. -/
theorem hasFDerivAt_heat {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    HasFDerivAt (heatKernel τ)
      (∑ k : Fin 3, (-(x k / (2 * τ)) * heatKernel τ x) • (EuclideanSpace.proj k : Space →L[ℝ] ℝ)) x := by
  have h := (((hasFDerivAt_normSq x).neg.mul_const (1 / (4 * τ))).exp).const_mul
    ((4 * π * τ) ^ (-(3 / 2 : ℝ)))
  have h' : HasFDerivAt (heatKernel τ) _ x :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => heatKernel_eq τ z)
  refine h'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hτ0 : τ ≠ 0 := hτ.ne'
  rw [heatKernel_eq τ x]
  simp [Fin.sum_univ_three]
  field_simp
  ring

theorem proj_unitVector (i k : Fin 3) :
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ) (unitVector i) = if k = i then 1 else 0 := by
  simp [unitVector, PiLp.single_apply]

theorem heatGradient_unitVector {τ : ℝ} (x : Space) (i : Fin 3) :
    (∑ k : Fin 3, (-(x k / (2 * τ)) * heatKernel τ x) • (EuclideanSpace.proj k : Space →L[ℝ] ℝ))
      (unitVector i) = -(x i / (2 * τ)) * heatKernel τ x := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, proj_unitVector, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For `τ > 0`, the derivative at `x` in the direction `eᵢ` of
`z ↦ (z_j z_k/(4τ²) - δⱼₖ/(2τ)) G_τ(z)`, by the product rule. It is `(x_j x_k/(4τ²) - δⱼₖ/(2τ))
(-x_i/(2τ)) G_τ(x) + G_τ(x) (x_j δₖᵢ + x_k δⱼᵢ)/(4τ²)`, where `G_τ = heatKernel τ`. -/
theorem fderiv_weighted_unitVector {τ : ℝ} (hτ : 0 < τ) (x : Space) (i j k : Fin 3) :
    fderiv ℝ (fun z : Space =>
        (z j * z k / (4 * τ ^ 2) - (if j = k then 1 / (2 * τ) else 0)) * heatKernel τ z) x
        (unitVector i) =
      (x j * x k / (4 * τ ^ 2) - (if j = k then 1 / (2 * τ) else 0)) *
          (-(x i / (2 * τ)) * heatKernel τ x) +
        heatKernel τ x * ((x j * (if k = i then 1 else 0) + x k * (if j = i then 1 else 0)) *
          (1 / (4 * τ ^ 2))) := by
  have hj : HasFDerivAt (fun z : Space => z j) (EuclideanSpace.proj j : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt
  have hk : HasFDerivAt (fun z : Space => z k) (EuclideanSpace.proj k : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt
  have hp := (((hj.mul hk).mul_const (1 / (4 * τ ^ 2))).sub_const
    (if j = k then 1 / (2 * τ) else 0)).mul (hasFDerivAt_heat hτ x)
  have hp' : HasFDerivAt (fun z : Space =>
      (z j * z k / (4 * τ ^ 2) - (if j = k then 1 / (2 * τ) else 0)) * heatKernel τ z) _ x :=
    hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, mul_one_div])
  rw [hp'.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, heatGradient_unitVector, proj_unitVector,
    Pi.mul_apply, mul_one_div]
  ring

end Internal.HeatPartials

/-- The proposition `HeatKernelPartials`. For `τ > 0` and every `x`, the heat kernel
`G_τ = heatKernel τ` has at `x` the derivative `v ↦ Σₖ (-x_k/(2τ) G_τ(x)) v_k`, and the derivative
in the direction `eᵢ` of `z ↦ (z_j z_k/(4τ²) - δⱼₖ/(2τ)) G_τ(z)` at `x` is
`heatKernelThird i j k τ x`. -/
theorem heatKernelPartials_holds : HeatKernelPartials := by
  intro τ hτ x
  refine ⟨Internal.HeatPartials.hasFDerivAt_heat hτ x, fun i j k => ?_⟩
  rw [Internal.HeatPartials.fderiv_weighted_unitVector hτ x i j k, heatKernelThird]
  have hτ0 : τ ≠ 0 := hτ.ne'
  split_ifs <;> subst_vars <;> (try contradiction) <;> field_simp <;> ring

end Breakdown.FarField
