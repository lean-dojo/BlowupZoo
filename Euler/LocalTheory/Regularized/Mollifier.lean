/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Euler.Mean.Translation.Time.Basic
public import Euler.Analysis.Lp.Smooth.Field.Basic
import Euler.Analysis.IsometricAction.DerivativeBound
public import PDE.Analysis.Integration.ConvolutionL2Derivative

/-!
# Symmetric mollifiers on L²

The mollifier `mollifier n` convolves an `L²` field with the normalized bump `kernel n`,
supported in the ball of radius `2·cutoffScale n`. The kernel is smooth, compactly
supported, nonnegative, even and of integral one. Mollification is a symmetric contraction
that commutes with translations, and its translation orbit is smooth. It converges to the
identity, with error `‖ρₙ * A - A‖₂ ≤ 2·cutoffScale n·‖∇A‖₂` on smooth fields. These are the
approximate identities used by the regularized equation of §5.1. The operator is LeanPDE's
`L²` convolution `PDE.Analysis.convolutionL2CLM`, and its contraction, symmetry,
translation and smoothness properties come from there.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.OrdinaryMollifier

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.NoncompactTransport EulerLpTranslation.SmoothL2Field
open scoped ContDiff Topology

/-- The smooth bump equal to one on the ball of radius `cutoffScale n` and supported in radius
`2·cutoffScale n`. -/
def bump (n : ℕ) : ContDiffBump (0 : ℝ^3) where
  rIn := cutoffScale n
  rOut := 2 * cutoffScale n
  rIn_pos := cutoffScale_pos n
  rIn_lt_rOut := by have h := cutoffScale_pos n; linarith

/-- The normalized bump, of integral one. -/
def kernel (n : ℕ) : ℝ^3 → ℝ := (bump n).normed volume

/-- The kernel is smooth. -/
private theorem kernel_smooth (n : ℕ) : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
/-- The kernel has compact support. -/
private theorem kernel_compact (n : ℕ) :
    HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
/-- The kernel is nonnegative. -/
private theorem kernel_nonneg (n : ℕ) (x : ℝ^3) : 0 ≤ kernel n x := (bump n).nonneg_normed x
/-- The kernel has integral one. -/
private theorem kernel_integral (n : ℕ) : ∫ x, kernel n x = 1 := (bump n).integral_normed
/-- The kernel is integrable. -/
theorem kernel_integrable (n : ℕ) : Integrable (kernel n) := (bump n).integrable_normed
/-- The kernel is even. -/
private theorem kernel_neg (n : ℕ) (x : ℝ^3) : kernel n (-x) = kernel n x := (bump n).normed_neg x

/-- Translation by `a` is LeanPDE's `L²` translation by `-a`. -/
private theorem translation_eq_translateL2 (a : ℝ^3) (u : L2) :
    translation a u = PDE.Analysis.translateL2 ℝ (-a) u := by
  apply Lp.ext
  filter_upwards [translation_ae a u, PDE.Analysis.translateL2_ae_eq ℝ (-a) u] with x h1 h2
  rw [h1, h2, sub_neg_eq_add]

/-- Mollification, the `L²` convolution with `kernel n`. -/
@[expose] def mollifier (n : ℕ) : L2 →L[ℝ] L2 :=
  PDE.Analysis.convolutionL2CLM (kernel n) (kernel_integrable n)

/-- Mollification as the Bochner integral `∫ ρₙ(y)·τ₋ᵧu dy`. -/
private theorem mollify_eq_integral (n : ℕ) (u : L2) :
    mollifier n u = ∫ y : ℝ^3, kernel n y • translation (-y) u := by
  simp only [translation_eq_translateL2, neg_neg]
  rfl

/-- The integrand of `mollify_eq_integral` is integrable. -/
private theorem kernel_orbit_integrable (n : ℕ) (u : L2) :
    Integrable (fun y : ℝ^3 ↦ kernel n y • translation (-y) u) := by
  simpa only [translation_eq_translateL2, neg_neg] using
    PDE.Analysis.integrable_smul_translateL2 (kernel_integrable n) u

/-- Mollification is a contraction. -/
theorem mollify_norm_le (n : ℕ) (u : L2) : ‖mollifier n u‖ ≤ ‖u‖ := by
  have h : ‖mollifier n‖ ≤ 1 := (PDE.Analysis.norm_convolutionL2CLM_le _ _).trans_eq
    (by simp_rw [Real.norm_of_nonneg (kernel_nonneg n _), kernel_integral])
  exact ((mollifier n).le_of_opNorm_le h u).trans_eq (one_mul _)

/-- Mollification commutes with translations. -/
theorem mollify_translation (n : ℕ) (a : ℝ^3) (u : L2) :
    translation a (mollifier n u) = mollifier n (translation a u) := by
  simp only [translation_eq_translateL2]
  exact PDE.Analysis.translateL2_convolutionL2CLM _ _ _ _

/-- The translation orbit of a mollified field is smooth. -/
theorem mollify_smooth (n : ℕ) (u : L2) :
    ContDiff ℝ ∞ (fun a ↦ translation a (mollifier n u)) := by
  simp only [translation_eq_translateL2, mollifier, PDE.Analysis.translate_neg_convolutionL2CLM_eq]
  exact (kernel_compact n).contDiff_convolution_left _ (kernel_smooth n)
    ((PDE.Analysis.continuous_translateL2 ℝ u).comp continuous_neg).locallyIntegrable

/-- Mollification is symmetric. -/
theorem mollify_symmetric (n : ℕ) (u v : L2) :
    ⟪mollifier n u, v⟫_ℝ = ⟪u, mollifier n v⟫_ℝ :=
  PDE.Analysis.inner_convolutionL2CLM_eq_of_even _ _ (kernel_neg n) u v

/-- `‖τₐA - A‖₂ ≤ ‖∇A‖₂·|a|` for smooth fields. -/
private theorem translation_increment (A : EulerLpTranslation.SmoothL2Field ℝ^3) (a : ℝ^3) :
    ‖translation a A.toLp - A.toLp‖ ≤ ‖A.derivative.toLp‖ * ‖a‖ := by
  have h := A.translation_hasFDerivAt 0
  simp only [EulerLpTranslation.translation_zero] at h
  exact (Euler.IsometricAction.norm_sub_le_of_hasFDerivAt translation translation_add
      translation_zero
    A.toLp _ h a).trans (mul_le_mul_of_nonneg_right
      (Euler.LpDerivative.derivativeMap_norm_le _ _) (norm_nonneg _))

/-- `‖ρₙ * A - A‖₂ ≤ 2·cutoffScale n·‖∇A‖₂` for smooth fields. -/
theorem mollify_error (n : ℕ) (A : EulerLpTranslation.SmoothL2Field ℝ^3) :
    ‖mollifier n A.toLp - A.toLp‖ ≤ (2 * cutoffScale n) * ‖A.derivative.toLp‖ := by
  have he : mollifier n A.toLp - A.toLp =
      ∫ y : ℝ^3, kernel n y • (translation (-y) A.toLp - A.toLp) := by
    simp only [smul_sub, integral_sub (kernel_orbit_integrable n A.toLp)
      ((kernel_integrable n).smul_const A.toLp), integral_smul_const, kernel_integral,
      one_smul, mollify_eq_integral]
  rw [he]
  have h := norm_integral_le_of_norm_le
    ((kernel_integrable n).mul_const ((2 * cutoffScale n) * ‖A.derivative.toLp‖))
    (f := fun y : ℝ^3 ↦ kernel n y • (translation (-y) A.toLp - A.toLp)) ?_
  · simpa only [integral_mul_const, kernel_integral, one_mul] using h
  apply Eventually.of_forall
  intro y
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg n y)]
  by_cases hy : kernel n y = 0
  · simp only [hy, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg n y)
  apply (translation_increment A (-y)).trans
  rw [norm_neg, mul_comm (2 * cutoffScale n)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hs : y ∈ Function.support ((bump n).normed volume) := hy
  rw [(bump n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hs
  exact hs.le

end Euler.OrdinaryMollifier
