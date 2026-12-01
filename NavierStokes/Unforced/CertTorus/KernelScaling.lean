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
# The scaling of the heat kernel and of the Leray kernel

Under the parabolic scaling `(τ, x) ↦ (μτ, √μ x)` the heat kernel is multiplied by `μ^{-3/2}` and
the Leray kernel by `μ⁻²`. `Breakdown.FarField.kernelScaling_holds` proves this proposition,
`KernelScaling`: for `μ > 0`, `τ > 0` and every `x`,
`heatKernel (μτ) (√μ x) = μ^{-3/2} heatKernel τ x` and
`lerayKernel i j k (μτ) (√μ x) = μ⁻² lerayKernel i j k τ x`.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, as a hypothesis of
`Breakdown.FarField.duhamelChangeOfVariables_of_kernel`.

## Motivation

In the Duhamel formula of an orbit the convolutions with the kernels are dilated by
`e^{-(s - σ)}`. In the integral equation of a profile the dilation acts on the field instead.
The change of variables between the two uses how the kernels behave under the parabolic
scaling `(τ, x) ↦ (μτ, √μ x)`. This is the proposition `KernelScaling`. It serves the integral
equation of an orbit in the proof that a weak profile gives a profile, on the way from a cell
system to the statement on the torus (question `unforced`).

## The idea

With `μ = s²` the heat kernel satisfies `G_{s²τ}(s x) = s⁻³ G_τ(x)`, directly from its
formula. Its third derivative has three more factors of `1/s`:
`heatKernelThird (s²ρ) (s x) = s⁻⁶ heatKernelThird ρ x`. In the integral over `ρ > s²τ` the
substitution `ρ = s²ρ'` gives a factor `s²`, so the integral part of the Leray kernel scales
with `s⁻⁴`. The first part, `x_k/(2τ)` times the heat kernel, scales with `s⁻¹ · s⁻³`. So
`lerayKernel (μτ) (√μ x) = μ⁻² lerayKernel τ x`.

## Main results

* **general lemma** `Breakdown.FarField.kernelScaling_holds`: the proposition `KernelScaling`. For
  `μ > 0`, `τ > 0` and every `x`: `heatKernel (μτ) (√μ x) = μ^{-3/2} heatKernel τ x` and
  `lerayKernel i j k (μτ) (√μ x) = μ⁻² lerayKernel i j k τ x`.
* **general lemma** `Breakdown.FarField.KernelScalingInternal.heatKernel_dilate`,
  `Breakdown.FarField.KernelScalingInternal.heatKernelThird_dilate`,
  `Breakdown.FarField.KernelScalingInternal.integral_heatKernelThird_dilate`: the three
  scaling identities with `s > 0`, with the factors `s⁻³`, `s⁻⁶` and `s⁻⁴`.

## Relations

`Breakdown.FarField.KernelScaling` is defined in
`NavierStokes.Unforced.CertTorus.KernelStatements`, the kernels in
`NavierStokes.Unforced.CertTorus.Defs`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; it is the hypothesis of
`Breakdown.FarField.duhamelChangeOfVariables_of_kernel`.

## What stays open

Nothing: the identities are proved at every point.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

namespace KernelScalingInternal

theorem heatKernel_dilate {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (x : Space) :
    heatKernel (s ^ 2 * τ) (s • x) = (s ^ 3)⁻¹ * heatKernel τ x := by
  unfold heatKernel
  have h1 : 4 * π * (s ^ 2 * τ) = s ^ 2 * (4 * π * τ) := by ring
  have h2 : (s ^ 2) ^ (-(3 / 2 : ℝ)) = (s ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have h3 : -(‖s • x‖ ^ 2) / (4 * (s ^ 2 * τ)) = -(‖x‖ ^ 2) / (4 * τ) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), h2, h3]
  ring

theorem heatKernelThird_dilate {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (i j k : Fin 3) (x : Space) :
    heatKernelThird i j k (s ^ 2 * ρ) (s • x) = (s ^ 6)⁻¹ * heatKernelThird i j k ρ x := by
  unfold heatKernelThird
  rw [heatKernel_dilate hs hρ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hs' := hs.ne'
  have hρ' := hρ.ne'
  split_ifs <;> field_simp <;> ring

theorem integral_heatKernelThird_dilate {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (i j k : Fin 3)
    (x : Space) :
    ∫ ρ in Ioi (s ^ 2 * τ), heatKernelThird i j k ρ (s • x) =
      (s ^ 4)⁻¹ * ∫ ρ in Ioi τ, heatKernelThird i j k ρ x := by
  rw [← integral_comp_mul_left_Ioi' (fun ρ => heatKernelThird i j k ρ (s • x)) τ
    (by positivity : (0 : ℝ) < s ^ 2)]
  have h : ∫ ρ in Ioi τ, heatKernelThird i j k (s ^ 2 * ρ) (s • x) =
      ∫ ρ in Ioi τ, (s ^ 6)⁻¹ * heatKernelThird i j k ρ x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    exact heatKernelThird_dilate hs (lt_trans hτ hρ) i j k x
  rw [h, integral_const_mul, smul_eq_mul]
  have hs' := hs.ne'
  field_simp

end KernelScalingInternal

open KernelScalingInternal in
/-- The proposition `KernelScaling`. For `μ > 0`, `τ > 0` and every `x`:
`heatKernel (μτ) (√μ x) = μ^{-3/2} heatKernel τ x` and
`lerayKernel i j k (μτ) (√μ x) = μ⁻² lerayKernel i j k τ x`. -/
theorem kernelScaling_holds : KernelScaling := by
  intro μ hμ τ hτ x
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ μ = s ^ 2 := ⟨Real.sqrt μ, Real.sqrt_pos.2 hμ, (Real.sq_sqrt hμ.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  refine ⟨?_, fun i j k => ?_⟩
  · rw [heatKernel_dilate hs hτ]
    ring
  · unfold lerayKernel
    rw [heatKernel_dilate hs hτ, integral_heatKernelThird_dilate hs hτ]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hs' := hs.ne'
    have hτ' := hτ.ne'
    split_ifs <;> field_simp
    ring

end Breakdown.FarField
