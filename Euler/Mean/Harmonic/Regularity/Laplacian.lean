/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Gradient

public import Euler.Mean.Harmonic.Energy.Basic
import PDE.FDeriv.Operators
import PDE.Analysis.Calculus.DivergenceTrace

/-!
# The Laplacian and the Caccioppoli inequality

The Laplacian in the harmonic argument is the canonical one, the trace of the Hessian, equal to
the sum of pure second coordinate derivatives and to `div ∇`. With it the localized energy
identity takes its classical form, and the Caccioppoli inequality `∫ η² |∇h|² ≤ 4 ∫ h² |∇η|²`
follows with an explicit constant. The coordinate form of the Laplacian and the identity
`Δ = div ∇` come from LeanPDE's coordinate Laplacian and divergence.

## Main results

* `caccioppoli_identity_of_laplacian`: the localized energy identity.
* `caccioppoli_bound`: the Caccioppoli inequality.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open PDE.Analysis (contDiff_top_gradient)
open scoped ContDiff Gradient
open PDE (laplacian_eq_divergence_gradient)

/-- The Laplacian is the sum of the pure second partial derivatives. -/
theorem laplacian_eq_coordinate_sum (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    Δ f x = ∑ i : Fin 3, ∂[i] ∂[i] f x :=
  (hf.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian.symm

/-- For smooth `f`, `div ∇f` is the Laplacian `Δ f`. -/
theorem divergence_gradient_eq_laplacian (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    divergence (∇ f) x = Δ f x := by
  rw [← (hf.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian,
    laplacian_eq_divergence_gradient]
  exact (PDE.Analysis.divergence_eq_trace_fderiv
    ((contDiff_top_gradient hf).differentiable (by simp) x)).symm

/-- Localized energy identity `∫|∇(ηh)|² = ∫ h²|∇η|²` for `h` harmonic on the support of `η`. -/
private theorem caccioppoli_identity_of_laplacian (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) :
    (∫ x, ‖∇ (η * h) x‖ ^ 2) = ∫ x, h x ^ 2 * ‖∇ η x‖ ^ 2 :=
  caccioppoli_identity η h hcη hη hh
    (fun x hx ↦ (divergence_gradient_eq_laplacian h hh x).trans (hharmonic x hx))

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private theorem norm_sub_sq_le_twice (a b : ℝ^3) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Caccioppoli inequality `∫ η² |∇h|² ≤ 4 ∫ h² |∇η|²` for `h` harmonic on the support of the
compactly supported `η`. -/
theorem caccioppoli_bound (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) :
    (∫ x, η x ^ 2 * ‖∇ h x‖ ^ 2) ≤
      4 * ∫ x, h x ^ 2 * ‖∇ η x‖ ^ 2 := by
  have hcProduct : HasCompactSupport (η * h) := hcη.mul_right (f' := h)
  have hcA : HasCompactSupport (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    hcProduct.gradient.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)
  have hcC : HasCompactSupport (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) :=
    (hcη.gradient.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)).mul_left
      (f := fun x ↦ h x ^ 2)
  have hcD : HasCompactSupport (fun x ↦ η x ^ 2 * ‖∇ h x‖ ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ ↦ s ^ 2) (by simp)).mul_right
      (f' := fun x ↦ ‖∇ h x‖ ^ 2)
  have hA : Integrable (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    ((contDiff_top_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport hcA
  have hC : Integrable (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) :=
    ((hh.continuous.pow 2).mul
        ((contDiff_top_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport hcC
  have hD : Integrable (fun x ↦ η x ^ 2 * ‖∇ h x‖ ^ 2) :=
    ((hη.continuous.pow 2).mul
        ((contDiff_top_gradient hh).continuous.norm.pow 2)).integrable_of_hasCompactSupport hcD
  have hpoint (x : ℝ^3) : η x ^ 2 * ‖∇ h x‖ ^ 2 ≤
      2 * ‖∇ (η * h) x‖ ^ 2 + 2 * (h x ^ 2 * ‖∇ η x‖ ^ 2) := by
    have heq : η x • ∇ h x = ∇ (η * h) x - h x • ∇ η x := by
      rw [gradient_mul ((hη.differentiable (by simp)).differentiableAt)
        ((hh.differentiable (by simp)).differentiableAt)]
      abel
    have hnorm := norm_sub_sq_le_twice (∇ (η * h) x) (h x • ∇ η x)
    rw [← heq] at hnorm
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hnorm
  have hint := integral_mono hD ((hA.const_mul 2).add (hC.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_add (hA.const_mul 2) (hC.const_mul 2), integral_const_mul,
    integral_const_mul, caccioppoli_identity_of_laplacian η h hcη hη hh hharmonic] at hint
  linarith

end EulerMeanHarmonic
