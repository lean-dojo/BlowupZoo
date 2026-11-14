/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.WholeSpace.Gaussian.Basic
public import CAS.ExactTactic

/-!
# First and second derivatives of the Gaussian kernel

The directional derivatives of the Gaussian are `firstKernel t a = -2t⁻¹⟪x,a⟫·kernel t` and
`secondKernel t a b = (4t⁻²⟪x,a⟫⟪x,b⟫ - 2t⁻¹⟪a,b⟫)·kernel t`. Both are dominated by the wide
Gaussian `wideKernel t`, which has variance doubled and integral `2^{3/2}`. The bounds are
`2t⁻¹(1+2t)|a|·wideKernel` for the first kernel and `10t⁻¹|a||b|·wideKernel` for the second.
They give integrability and the derivative bounds of Gaussian averages used in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace Filter
open scoped ContDiff ENNReal RealInnerProductSpace

/-- The wide Gaussian `(πt)^{-3/2}·exp(-|x|²/(2t))`. -/
@[expose] def wideKernel (t : ℝ) (x : ℝ^3) : ℝ :=
  normalization t * Real.exp (-(2 * t)⁻¹ * ‖x‖ ^ 2)

/-- The directional derivative `-2t⁻¹⟪x,a⟫·kernel t x` of the Gaussian. -/
@[expose] def firstKernel (t : ℝ) (a x : ℝ^3) : ℝ :=
  (-2 * t⁻¹ * ⟪x, a⟫_ℝ) * kernel t x

/-- The second directional derivative `(4t⁻²⟪x,a⟫⟪x,b⟫ - 2t⁻¹⟪a,b⟫)·kernel t x`. -/
@[expose] def secondKernel (t : ℝ) (a b x : ℝ^3) : ℝ :=
  (4 * t⁻¹ ^ 2 * ⟪x, a⟫_ℝ*⟪x, b⟫_ℝ - 2 * t⁻¹ * ⟪a, b⟫_ℝ) * kernel t x

/-- The first kernel is smooth. -/
theorem firstKernel_smooth (t : ℝ) (a : ℝ^3) : ContDiff ℝ ∞ (firstKernel t a) := by
  unfold firstKernel
  exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).mul (kernel_smooth t)

/-- The second kernel is smooth. -/
private theorem secondKernel_smooth (t : ℝ) (a b : ℝ^3) :
    ContDiff ℝ ∞ (secondKernel t a b) := by
  unfold secondKernel
  exact (((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).mul
    (contDiff_id.inner ℝ contDiff_const)).sub contDiff_const).mul (kernel_smooth t)

/-- The derivative of the kernel in direction `a` is `firstKernel t a`. -/
theorem kernel_fderiv (t : ℝ) (a x : ℝ^3) :
    fderiv ℝ (kernel t) x a = firstKernel t a x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-t⁻¹)).exp).const_mul
    (normalization t)
  have he := congrArg (fun A : ℝ^3 →L[ℝ] ℝ ↦ A a) h.fderiv
  change fderiv ℝ (kernel t) x a = _ at he
  rw [he]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, firstKernel, kernel]
  ring

/-- The derivative of `firstKernel t a` in direction `b` is `secondKernel t a b`. -/
theorem firstKernel_fderiv (t : ℝ) (a b x : ℝ^3) :
    fderiv ℝ (firstKernel t a) x b = secondKernel t a b x := by
  have hi : HasFDerivAt (fun y : ℝ^3 ↦ ⟪y, a⟫_ℝ) (innerSL ℝ a) x := by
    have h0 : HasFDerivAt (fun y : ℝ^3 ↦ ⟪a, y⟫_ℝ) (innerSL ℝ a) x :=
      (innerSL ℝ a).hasFDerivAt
    simpa only [real_inner_comm a] using h0
  have h := (hi.const_mul (-2 * t⁻¹)).mul ((kernel_smooth t).differentiable (by simp) x).hasFDerivAt
  have he := congrArg (fun A : ℝ^3 →L[ℝ] ℝ ↦ A b) h.fderiv
  change fderiv ℝ (firstKernel t a) x b = _ at he
  rw [he]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, kernel_fderiv, firstKernel, secondKernel]
  ring

/-- The wide Gaussian is integrable. -/
theorem wideKernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (wideKernel t) :=
  (exp_integrable (inv_pos.mpr (by positivity : 0 < 2 * t))).const_mul _

/-- The wide Gaussian has integral `2^{3/2}`. -/
theorem integral_wideKernel {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ^3, wideKernel t x) = (2:ℝ) ^ ((3:ℝ) / 2) := by
  have h (x : ℝ^3) : wideKernel t x = (2:ℝ) ^ ((3:ℝ) / 2) * kernel (2 * t) x := by
    unfold wideKernel kernel normalization
    cas using ht
  simp_rw [h, integral_const_mul, integral_kernel (by positivity : 0 < 2 * t), mul_one]

/-- The kernel is dominated by the wide Gaussian. -/
private theorem kernel_le_wideKernel {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    kernel t x ≤ wideKernel t x := by
  apply mul_le_mul_of_nonneg_left _ (normalization_pos ht).le
  apply Real.exp_le_exp.mpr
  have hi : (2 * t)⁻¹ ≤ t⁻¹ := by apply inv_anti₀ ht; linarith
  nlinarith [sq_nonneg ‖x‖]

/-- A Gaussian absorbs its quadratic factor at twice the spatial variance. -/
theorem norm_sq_kernel_le {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    ‖x‖ ^ 2 * kernel t x ≤ 2 * t * wideKernel t x := by
  let s : ℝ := (2 * t)⁻¹ * ‖x‖ ^ 2
  have hse : s ≤ Real.exp s := le_trans (by linarith) (Real.add_one_le_exp s)
  have he : s * Real.exp (-2 * s) ≤ Real.exp (-s) := by
    calc
      _ ≤ Real.exp s * Real.exp (-2 * s) := mul_le_mul_of_nonneg_right hse (Real.exp_pos _).le
      _ = _ := by cas
  have h := mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity : 0 ≤ 2 * t)
    (normalization_pos ht).le)
  calc
    _ = (2 * t * normalization t) * (s * Real.exp (-2 * s)) := by
      unfold kernel
      dsimp [s]
      cas using ht
    _ ≤ (2 * t * normalization t) * Real.exp (-s) := h
    _ = _ := by unfold wideKernel; dsimp [s]; cas

/-- `|x|·kernel t x ≤ (1+2t)·wideKernel t x`. -/
private theorem norm_kernel_le {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    ‖x‖ * kernel t x ≤ (1 + 2 * t) * wideKernel t x := by
  have h : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  calc
    _ ≤ (1 + ‖x‖ ^ 2) * kernel t x := mul_le_mul_of_nonneg_right h (kernel_nonneg ht x)
    _ = kernel t x + ‖x‖ ^ 2 * kernel t x := by ring
    _ ≤ wideKernel t x + 2 * t * wideKernel t x :=
      add_le_add (kernel_le_wideKernel ht x) (norm_sq_kernel_le ht x)
    _ = _ := by ring

/-- `|firstKernel t a x| ≤ 2t⁻¹(1+2t)|a|·wideKernel t x`. -/
private theorem firstKernel_bound {t : ℝ} (ht : 0 < t) (a x : ℝ^3) :
    ‖firstKernel t a x‖ ≤ (2 * t⁻¹ * (1 + 2 * t) * ‖a‖) * wideKernel t x := by
  have h : ‖⟪x, a⟫_ℝ‖ ≤ ‖x‖ * ‖a‖ := norm_inner_le_norm x a
  calc
    _ = 2 * t⁻¹ * ‖⟪x, a⟫_ℝ‖ * kernel t x := by
      simp only [firstKernel, norm_mul, norm_neg, Real.norm_ofNat,
        Real.norm_of_nonneg (inv_pos.mpr ht).le, Real.norm_of_nonneg (kernel_nonneg ht x)]
    _ ≤ 2 * t⁻¹ * (‖x‖ * ‖a‖) * kernel t x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
        (kernel_nonneg ht x)
    _ = (2 * t⁻¹ * ‖a‖) * (‖x‖ * kernel t x) := by ring
    _ ≤ (2 * t⁻¹ * ‖a‖) * ((1 + 2 * t) * wideKernel t x) :=
      mul_le_mul_of_nonneg_left (norm_kernel_le ht x) (by positivity)
    _ = _ := by ring

/-- `|secondKernel t a b x| ≤ 10t⁻¹|a||b|·wideKernel t x`. -/
theorem secondKernel_bound {t : ℝ} (ht : 0 < t) (a b x : ℝ^3) :
    ‖secondKernel t a b x‖ ≤ (10 * t⁻¹ * ‖a‖ * ‖b‖) * wideKernel t x := by
  have hab : ‖⟪a, b⟫_ℝ‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm a b
  have hxa : ‖⟪x, a⟫_ℝ‖ ≤ ‖x‖ * ‖a‖ := norm_inner_le_norm x a
  have hxb : ‖⟪x, b⟫_ℝ‖ ≤ ‖x‖ * ‖b‖ := norm_inner_le_norm x b
  have hpoly : ‖4 * t⁻¹ ^ 2 * ⟪x, a⟫_ℝ*⟪x, b⟫_ℝ - 2 * t⁻¹ * ⟪a, b⟫_ℝ‖ ≤
      4 * t⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖a‖ * ‖b‖ + 2 * t⁻¹ * ‖a‖ * ‖b‖ := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, norm_pow, Real.norm_ofNat,
      Real.norm_of_nonneg (inv_pos.mpr ht).le]
    calc
      _ = 4 * t⁻¹ ^ 2 * (‖⟪x, a⟫_ℝ‖ * ‖⟪x, b⟫_ℝ‖) + 2 * t⁻¹ * ‖⟪a, b⟫_ℝ‖ := by ring
      _ ≤ 4 * t⁻¹ ^ 2 * ((‖x‖ * ‖a‖) * (‖x‖ * ‖b‖)) + 2 * t⁻¹ * (‖a‖ * ‖b‖) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul hxa hxb (norm_nonneg _) (by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_left hab (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (4 * t⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖a‖ * ‖b‖ + 2 * t⁻¹ * ‖a‖ * ‖b‖) * kernel t x := by
      rw [secondKernel, norm_mul, Real.norm_of_nonneg (kernel_nonneg ht x)]
      exact mul_le_mul_of_nonneg_right hpoly (kernel_nonneg ht x)
    _ = (4 * t⁻¹ ^ 2 * ‖a‖ * ‖b‖) * (‖x‖ ^ 2 * kernel t x) +
        (2 * t⁻¹ * ‖a‖ * ‖b‖) * kernel t x := by ring
    _ ≤ (4 * t⁻¹ ^ 2 * ‖a‖ * ‖b‖) * (2 * t * wideKernel t x) +
        (2 * t⁻¹ * ‖a‖ * ‖b‖) * wideKernel t x :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_sq_kernel_le ht x) (by positivity))
        (mul_le_mul_of_nonneg_left (kernel_le_wideKernel ht x) (by positivity))
    _ = _ := by cas using ht

/-- The first kernel is integrable. -/
theorem firstKernel_integrable {t : ℝ} (ht : 0 < t) (a : ℝ^3) :
    Integrable (firstKernel t a) := by
  apply ((wideKernel_integrable ht).const_mul (2 * t⁻¹ * (1 + 2 * t) * ‖a‖)).mono'
    (firstKernel_smooth t a).continuous.aestronglyMeasurable
  exact Eventually.of_forall (firstKernel_bound ht a)

/-- The second kernel is integrable. -/
theorem secondKernel_integrable {t : ℝ} (ht : 0 < t) (a b : ℝ^3) :
    Integrable (secondKernel t a b) := by
  apply ((wideKernel_integrable ht).const_mul (10 * t⁻¹ * ‖a‖ * ‖b‖)).mono'
    (secondKernel_smooth t a b).continuous.aestronglyMeasurable
  exact Eventually.of_forall (secondKernel_bound ht a b)

/-- The two-derivative Gaussian kernel has the essential 1/t L¹ bound. -/
theorem secondKernel_L1_bound {t : ℝ} (ht : 0 < t) (a b : ℝ^3) :
    (∫ x : ℝ^3, ‖secondKernel t a b x‖) ≤
      (10 * (2:ℝ) ^ ((3:ℝ) / 2)) * t⁻¹ * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ∫ x : ℝ^3, (10 * t⁻¹ * ‖a‖ * ‖b‖) * wideKernel t x :=
      integral_mono (secondKernel_integrable ht a b).norm
        ((wideKernel_integrable ht).const_mul _) (secondKernel_bound ht a b)
    _ = _ := by rw [integral_const_mul, integral_wideKernel ht]; ring

end Euler.WholeSpaceGaussian
