/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral

/-!
# The heat term of the integral equation tends to zero

For a continuous bounded `W`, the heat term `similarityHeatPart W s T` of the Duhamel formula
between the times `s - log(1 + T)` and `s` tends to zero at every point as `T → ∞`.
`Breakdown.FarField.heatPartVanishes_of_heat` proves this, stated as
`HeatKernelBounds → HeatPartVanishes`: the term is `(1 + T)^{-1/2}` times a convolution with the
heat kernel, which has integral one. `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` passes
it to `Breakdown.FarField.integralEquationOfOrbit_of_kernel`.

## Motivation

The Duhamel formula of an orbit between the times `s - log(1 + T)` and `s` has a heat term,
`similarityHeatPart W s T`, and a nonlinear term. The integral equation of a profile has no
heat term: it is the limit `T → ∞`. This module proves that the heat term tends to zero at
every point, the proposition `HeatPartVanishes`. It serves the integral equation of an orbit
in the proof that a weak profile gives a profile, on the way from a cell system to the
statement on the torus (question `unforced`).

## The idea

The heat term is `(1 + T)^{-1/2}` times the convolution of the heat kernel at the time `T` with
a field bounded by `C`. The heat kernel is nonnegative and has integral one, so the
convolution is bounded by `C`. The factor `(1 + T)^{-1/2}` tends to zero. This factor is the
scaling of the velocity in self-similar variables: the past of the orbit is seen through a
dilation that shrinks it.

## Main results

* **all** `Breakdown.FarField.heatPartVanishes_of_heat`: `HeatKernelBounds` implies
  `HeatPartVanishes`: for `W` continuous in `(s, y)` with `‖W(s, y)‖ ≤ C`, every `s` and every
  `y`, `similarityHeatPart W s T y → 0` as `T → ∞`.

The module has 6 private lemmas: the heat kernel is nonnegative, integrable and has integral
one, and the convolution with it does not increase the supremum.

## Relations

`Breakdown.FarField.HeatPartVanishes` and `Breakdown.FarField.similarityHeatPart` are defined
in `NavierStokes.Unforced.CertTorus.KernelStatementsIntegral`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, as a hypothesis of
`Breakdown.FarField.integralEquationOfOrbit_of_kernel`.

## What stays open

Nothing: the limit is proved for every bounded continuous `W`.
-/

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FarField

private lemma heatKernel_eq_gaussian (τ : ℝ) (x : Space) :
    heatKernel τ x = (4 * π * τ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(4 * τ)⁻¹ * ‖x‖ ^ 2) := by
  unfold heatKernel
  rw [show -(‖x‖ ^ 2) / (4 * τ) = -(4 * τ)⁻¹ * ‖x‖ ^ 2 by ring]

private lemma integral_gaussian_space {τ : ℝ} (hτ : 0 < τ) :
    ∫ x : Space, Real.exp (-(4 * τ)⁻¹ * ‖x‖ ^ 2) = (4 * π * τ) ^ (3 / 2 : ℝ) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin,
    div_inv_eq_mul]
  norm_num
  ring_nf

private lemma integral_heatKernel_eq_one {τ : ℝ} (hτ : 0 < τ) : ∫ x : Space, heatKernel τ x = 1 := by
  simp_rw [heatKernel_eq_gaussian τ]
  rw [integral_const_mul, integral_gaussian_space hτ, Real.rpow_neg (by positivity),
    inv_mul_cancel₀ (by positivity)]

private lemma norm_heatConv_le {τ : ℝ} (hτ : 0 < τ) (f : Space → Space) (C : ℝ)
    (hf : ∀ z, ‖f z‖ ≤ C) (y : Space) : ‖heatConv τ f y‖ ≤ C := by
  have hint : Integrable (fun z => heatKernel τ (y - z) * C) :=
    ((integrable_heatKernel hτ).comp_sub_left y).mul_const C
  have hval : ∫ z, heatKernel τ (y - z) * C = C := by
    rw [integral_mul_const, integral_sub_left_eq_self (fun z => heatKernel τ z) volume y,
      integral_heatKernel_eq_one hτ, one_mul]
  unfold heatConv
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun z => ?_)).trans hval.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg_of_pos hτ _)]
  exact mul_le_mul_of_nonneg_left (hf z) (heatKernel_nonneg_of_pos hτ _)

/-- `HeatKernelBounds` implies `HeatPartVanishes`. The conclusion says that, for `W` continuous in
`(s, y)` with `‖W(s, y)‖ ≤ C`, every `s` and every `y`, `similarityHeatPart W s T y → 0` as `T → ∞`.
`HeatKernelBounds` bounds `heatKernel τ x`, `x_k/(2τ) heatKernel τ x` and
`heatKernelThird i j k τ x` by `C/(‖x‖ + √τ)^p` with `p = 3`, `4` and `6`, for `τ > 0`. -/
theorem heatPartVanishes_of_heat : HeatKernelBounds → HeatPartVanishes := by
  intro _ W _ C hC s y
  have hbound : ∀ T : ℝ, 0 < T → ‖similarityHeatPart W s T y‖ ≤ (Real.sqrt (1 + T))⁻¹ * C := by
    intro T hT
    unfold similarityHeatPart
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_heatConv_le hT _ C (fun z => hC _ _) y)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hsqrt : Tendsto (fun T : ℝ => Real.sqrt (1 + T)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hlim : Tendsto (fun T : ℝ => (Real.sqrt (1 + T))⁻¹ * C) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt).mul_const C
  exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono hbound) hlim

end Breakdown.FarField
