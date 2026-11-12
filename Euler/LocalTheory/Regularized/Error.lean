/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Limits.Advection

import Euler.Analysis.Sobolev.Embedding.Smooth
public import Euler.LocalTheory.Regularized.Regularizer
public import Euler.LocalTheory.Regularized.Flow
import Euler.LocalTheory.Sobolev.H3.Commutator
public import Euler.LocalTheory.Sobolev.HelmholtzField

/-!
# Regularization error of the Euler right side

The regularized right side converges to the projected Euler right side, uniformly on bounded
four-word sets. The smoothing error on a field with `q+1` word bound `M` is at most
`regularizerError n·M` in `q` words. The advection difference is controlled by the gradient
bound `120·smoothEmbeddingConstant·M` and the sup bound `13·smoothEmbeddingConstant·M`. The
total gives `regularizationCost M = (6·h3ProductConstant + 159·smoothEmbeddingConstant)·M²`,
where `159 = 120 + 13·3`. This is the consistency estimate of the approximation in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Euler.SmoothSobolev Finset
open scoped ContDiff Topology

/-- The smoothing error of `regularizer n` in `q` words is at most `regularizerError n·M`. -/
private theorem regularizer_error_words (n : ℕ) (A : SmoothL2Field ℝ^3)
    (hA : A.toLp ∈ solenoidalSpace) (q : ℕ) (M : ℝ) (hM : WordBound (q + 1) M A) :
    WordBound q (regularizerError n * M) (fieldSub ((regularizer n).field A.toLp) A) := by
  intro k hk w
  simp only [fieldSub, wordField_add, wordField_neg, toLp_addField, toLp_fieldNeg,
    SmoothingOperator.field_word, ← sub_eq_add_neg]
  have hp : solenoidalProjection (wordField A w).toLp = (wordField A w).toLp :=
    solenoidalSpace.starProjection_eq_self_iff.mpr (word_solenoidal A hA w)
  have h := regularizer_error_wordBound n (wordField A w) M
    (wordBound_wordField (wordBound_mono hM (by omega : k + 1 ≤ q + 1)) w)
  simpa only [hp] using h

/-- Pointwise gradient bound `120·smoothEmbeddingConstant·M` from a three-word bound `M`. -/
theorem wordBound_gradient {A : SmoothL2Field ℝ^3} {M : ℝ} (hM : WordBound 3 M A)
    (x : ℝ^3) : ‖fderiv ℝ A.field x‖ ≤ (120 * smoothEmbeddingConstant) * M := by
  have h := real_smooth_fderiv_le_H3 3 A.field A.smooth (fun j _ ↦ A.integrable j) x
  rw [← tensorNorm_eq] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (tensorNorm_three_le A M hM)
    (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg))).trans_eq (by ring)

/-- The advection of a field with four-word bound `M` has one-word bound `6·h3ProductConstant·M²`.
-/
private theorem advection_low_words (A : SmoothL2Field ℝ^3) (M : ℝ) (hM : WordBound 4 M A) :
    WordBound 1 (6 * h3ProductConstant * M ^ 2) (advectionField A A) := by
  intro k hk w
  apply (source_advection_outer A A M M (wordBound_mono hM (by omega)) hM (by omega) w).trans
  have hcoef : 3 * (2 : ℝ) ^ k ≤ 6 := by interval_cases k <;> norm_num
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef h3ProductConstant_nonneg) (wordBound_nonneg hM))
    (wordBound_nonneg hM)).trans_eq (by ring)

/-- The consistency constant `(6·h3ProductConstant + 159·smoothEmbeddingConstant)·M²`. -/
def regularizationCost (M : ℝ) : ℝ :=
    (6 * h3ProductConstant + 159 * smoothEmbeddingConstant) * M ^ 2

/-- The consistency constant is nonnegative. -/
theorem regularizationCost_nonneg (M : ℝ) : 0 ≤ regularizationCost M := by
  have := h3ProductConstant_nonneg
  have := smoothEmbeddingConstant_nonneg
  unfold regularizationCost
  positivity

/-- The regularized right side differs from the projected right side by at most
`regularizerError n·regularizationCost M`. -/
theorem regularized_rhs_error (n : ℕ) (A : SmoothL2Field ℝ^3)
    (hA : A.toLp ∈ solenoidalSpace) (M : ℝ) (hM : WordBound 4 M A) :
    ‖((regularizer n).rhs A.toLp).toLp - (projectedRhs A).toLp‖ ≤
      regularizerError n * regularizationCost M := by
  let S := regularizer n
  let B := S.field A.toLp
  have hB : WordBound 4 M B := S.field_wordBound A 4 M hM
  have he := regularizer_error_words n A hA 1 M (wordBound_mono hM (by omega))
  have he0 : ‖B.toLp - A.toLp‖ ≤ regularizerError n * M := by
    simpa only [toLp_fieldSub] using wordBound_toLp he
  have he1 : ‖B.jetLp 1 - A.jetLp 1‖ ≤ 3 * (regularizerError n * M) := by
    simpa only [jetLp_fieldSub, pow_one] using wordBound_jet_norm he (le_refl 1)
  have hadv : ‖(advectionField B B).toLp - (advectionField A A).toLp‖ ≤
      ((120 * smoothEmbeddingConstant) * M) * (regularizerError n * M) +
      ((13 * smoothEmbeddingConstant) * M) * (3 * (regularizerError n * M)) := by
    apply (advection_sub_norm B A _ _ (wordBound_gradient (wordBound_mono hB (by omega)))
      (wordBound_pointwise (wordBound_mono hM (by omega)))).trans
    exact add_le_add (mul_le_mul_of_nonneg_left he0
      (mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg) (wordBound_nonneg hM)))
      (mul_le_mul_of_nonneg_left he1
      (mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg) (wordBound_nonneg hM)))
  have hp := regularizer_error_wordBound n (advectionField B B) _ (advection_low_words B M hB)
  have hq : ‖solenoidalProjection (advectionField B B).toLp -
      solenoidalProjection (advectionField A A).toLp‖ ≤
      ‖(advectionField B B).toLp - (advectionField A A).toLp‖ := by
    rw [← map_sub]
    exact solenoidalProjection_apply_norm_le _
  have heq : ((regularizer n).rhs A.toLp).toLp - (projectedRhs A).toLp =
      -(S.op (advectionField B B).toLp - solenoidalProjection (advectionField A A).toLp) := by
    simp only [SmoothingOperator.rhs_toLp, SmoothingOperator.quadratic_apply,
        projectedRhs_toLp, S, B]
    abel
  rw [heq, norm_neg]
  apply (norm_sub_le_norm_sub_add_norm_sub (S.op (advectionField B B).toLp)
    (solenoidalProjection (advectionField B B).toLp)
    (solenoidalProjection (advectionField A A).toLp)).trans
  exact (add_le_add hp (hq.trans hadv)).trans_eq (by unfold regularizationCost; ring)

end EulerOrdinarySobolev
