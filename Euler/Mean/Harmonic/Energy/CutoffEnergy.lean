/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Gradient

public import Euler.Mean.Sobolev.Scalar

/-!
# Cutoff energy estimates

Integrability facts and pointwise majorants for the weighted energies that appear in the
Caccioppoli argument. A cutoff `η` whose support lies where `ρ = 1` is dominated by `ρ`, and so
is its gradient up to the gradient bound. This lets one Caccioppoli step feed the next with a
larger cutoff.

## Main results

* `caccioppoli_weighted_bound`: the Caccioppoli bound `∫ η² |∇h|² ≤ 4 C² ∫ ρ² h²`.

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

open MeasureTheory InnerProductSpace Laplacian
open PDE.Analysis (contDiff_top_gradient)
open scoped ContDiff Gradient
open PDE

/-- `η² h²` is integrable for a compactly supported continuous `η`. -/
theorem integrable_weighted_square (η h : ℝ^3 → ℝ) (hcη : HasCompactSupport η)
    (hη : Continuous η) (hh : Continuous h) : Integrable (fun x ↦ η x ^ 2 * h x ^ 2) := by
  have hc : HasCompactSupport (fun x ↦ η x ^ 2 * h x ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ ↦ s ^ 2) (by simp)).mul_right
      (f' := fun x ↦ h x ^ 2)
  exact ((hη.pow 2).mul (hh.pow 2)).integrable_of_hasCompactSupport hc

/-- `η² |∇h|²` is integrable for a compactly supported continuous `η`. -/
theorem integrable_weighted_gradient_square (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : Continuous η) (hh : ContDiff ℝ ∞ h) :
    Integrable (fun x ↦ η x ^ 2 * ‖∇ h x‖ ^ 2) := by
  have hc : HasCompactSupport (fun x ↦ η x ^ 2 * ‖∇ h x‖ ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ ↦ s ^ 2) (by simp)).mul_right
      (f' := fun x ↦ ‖∇ h x‖ ^ 2)
  exact ((hη.pow 2).mul
      ((contDiff_top_gradient hh).continuous.norm.pow 2)).integrable_of_hasCompactSupport hc

/-- `h² |∇η|²` is integrable for a compactly supported smooth `η`. -/
theorem integrable_square_gradient_cutoff (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : Continuous h) :
    Integrable (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) := by
  have hc : HasCompactSupport (fun x ↦ h x ^ 2 * ‖∇ η x‖ ^ 2) :=
    (hcη.gradient.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)).mul_left
      (f := fun x ↦ h x ^ 2)
  exact ((hh.pow 2).mul
      ((contDiff_top_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport hc

/-- The gradient vanishes off the topological support. -/
private theorem gradient_eq_zero_off_support (η : ℝ^3 → ℝ) {x : ℝ^3}
    (hx : x ∉ tsupport η) : ∇ η x = 0 := by
  simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

/-- If `|∇η| ≤ C` and `ρ = 1` on the support of `η`, then `|∇η|² ≤ C² ρ²`. -/
theorem cutoff_gradient_majorant (η ρ : ℝ^3 → ℝ) (C : ℝ)
    (hC : ∀ x, ‖∇ η x‖ ≤ C) (hρ : ∀ x ∈ tsupport η, ρ x = 1) (x : ℝ^3) :
    ‖∇ η x‖ ^ 2 ≤ C ^ 2 * ρ x ^ 2 := by
  by_cases hx : x ∈ tsupport η
  · rw [hρ x hx, one_pow, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  · rw [gradient_eq_zero_off_support η hx, norm_zero, zero_pow (by norm_num)]
    positivity

/-- If `|η| ≤ 1` and `ρ = 1` on the support of `η`, then `η² ≤ ρ²`. -/
theorem cutoff_square_majorant (η ρ : ℝ^3 → ℝ)
    (hη : ∀ x, |η x| ≤ 1) (hρ : ∀ x ∈ tsupport η, ρ x = 1) (x : ℝ^3) :
    η x ^ 2 ≤ ρ x ^ 2 := by
  by_cases hx : x ∈ tsupport η
  · rw [hρ x hx]
    nlinarith [sq_abs (η x), hη x, abs_nonneg (η x)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by norm_num)]
    positivity

/-- A squared partial derivative is at most the squared gradient norm. -/
theorem partialDeriv_sq_le_gradient_sq (h : ℝ^3 → ℝ) (i : Fin 3) (x : ℝ^3) :
    ∂[i] h x ^ 2 ≤ ‖∇ h x‖ ^ 2 := by
  rw [← gradient_apply_eq_partialDeriv]
  have hb := PiLp.norm_apply_le (∇ h x) i
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [Real.norm_eq_abs, sq_abs] using hs

/-- Caccioppoli with a larger weight: if `|∇η|² ≤ C² ρ²`, then `∫ η² |∇h|² ≤ 4 C² ∫ ρ² h²`. -/
theorem caccioppoli_weighted_bound (η ρ h : ℝ^3 → ℝ) (C : ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0)
    (hi : Integrable (fun x ↦ ρ x ^ 2 * h x ^ 2))
    (hbound : ∀ x, ‖∇ η x‖ ^ 2 ≤ C ^ 2 * ρ x ^ 2) :
    (∫ x, η x ^ 2 * ‖∇ h x‖ ^ 2) ≤
      4 * C ^ 2 * ∫ x, ρ x ^ 2 * h x ^ 2 := by
  have hmono : (∫ x, h x ^ 2 * ‖∇ η x‖ ^ 2) ≤
      C ^ 2 * ∫ x, ρ x ^ 2 * h x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_square_gradient_cutoff η h hcη hη hh.continuous)
      (hi.const_mul (C ^ 2))
    intro x
    nlinarith [mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (h x))]
  have hc := caccioppoli_bound η h hcη hη hh hharmonic
  nlinarith

end EulerMeanHarmonic
