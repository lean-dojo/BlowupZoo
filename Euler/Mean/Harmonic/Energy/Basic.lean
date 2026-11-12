/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Gradient

public import Euler.Mean.Solenoidal.Space

/-!
# Local energy identities for harmonic functions

The local mass estimate (3.23) rests on an interior L² estimate for a harmonic field. The argument
starts from the product rule for gradients and the localized Dirichlet energy identity
`∫|∇(ηh)|² = ∫ h²|∇η|²` for harmonic `h`, proved by integration by parts on ℝ³. No interior estimate
or mean-value formula is assumed.

## Main results

* `gradient_mul`: the product rule for gradients.
* `caccioppoli_identity`: the localized Dirichlet energy identity for harmonic `h`.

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

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
open PDE.Analysis (contDiff_top_gradient)
open scoped ContDiff Gradient

/-- Product rule for the gradient: `∇(fg) = g ∇f + f ∇g`. -/
theorem gradient_mul {f g : ℝ^3 → ℝ} {x : ℝ^3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (f * g) x =
      g x • ∇ f x + f x • ∇ g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Pointwise identity `|∇(ηh)|² = ⟪∇(η²h), ∇h⟫ + h²|∇η|²`. -/
theorem localized_gradient_identity (η h : ℝ^3 → ℝ)
    (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h) (x : ℝ^3) :
    ‖∇ (η * h) x‖ ^ 2 =
      ⟪∇ (η * (η * h)) x, ∇ h x⟫_ℝ +
        h x ^ 2 * ‖∇ η x‖ ^ 2 := by
  have hdη : DifferentiableAt ℝ η x := (hη.differentiable (by simp)).differentiableAt
  have hdh : DifferentiableAt ℝ h x := (hh.differentiable (by simp)).differentiableAt
  rw [← real_inner_self_eq_norm_sq,
    gradient_mul hdη hdh, gradient_mul hdη (hdη.mul hdh), gradient_mul hdη hdh]
  simp only [Pi.mul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [real_inner_comm (∇ h x) (∇ η x)]
  ring

/-- Localized Dirichlet energy identity `∫ |∇(ηh)|² = ∫ h² |∇η|²` for `h` with `div ∇h = 0` on the
support of the compactly supported `η`. -/
theorem caccioppoli_identity (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, divergence (∇ h) x = 0) :
    (∫ x, ‖∇ (η * h) x‖ ^ 2) =
      ∫ x, h x ^ 2 * ‖∇ η x‖ ^ 2 := by
  have hcProduct : HasCompactSupport (η * h) := hcη.mul_right (f' := h)
  have hcGradient : HasCompactSupport (∇ (η * h)) := hcProduct.gradient
  have hcGradientη : HasCompactSupport (∇ η) := hcη.gradient
  have hcSquaredη : HasCompactSupport (fun x ↦ ‖∇ η x‖ ^ 2) :=
    hcGradientη.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)
  have hcompactA : HasCompactSupport (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    hcGradient.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)
  have hcompactC : HasCompactSupport (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) :=
    hcSquaredη.mul_left (f := fun x ↦ h x ^ 2)
  have hA : Integrable (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    ((contDiff_top_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport
        hcompactA
  have hC : Integrable (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) :=
    ((hh.continuous.pow 2).mul
      ((contDiff_top_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hcompactC
  have hcTest : HasCompactSupport (η * (η * h)) := hcη.mul_right (f' := η * h)
  have hip := gradient_test_integration_by_parts (∇ h) (contDiff_top_gradient hh)
    (η * (η * h)) hcTest (hη.mul (hη.mul hh))
  have hzero (x : ℝ^3) : η x * (η x * h x) * divergence (∇ h) x = 0 := by
    by_cases hx : x ∈ tsupport η
    · rw [hharmonic x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  simp only [Pi.mul_apply] at hip
  simp_rw [hzero] at hip
  simp only [integral_zero, neg_zero] at hip
  have hrewrite : (fun x ↦
      ⟪∇ (η * (η * h)) x, ∇ h x⟫_ℝ) =
      (fun x ↦ ‖∇ (η * h) x‖ ^ 2 - h x ^ 2 * ‖∇ η x‖ ^ 2) := by
    funext x
    linarith [localized_gradient_identity η h hη hh x]
  rw [hrewrite, integral_sub hA hC] at hip
  exact sub_eq_zero.mp hip

end EulerMeanHarmonic
