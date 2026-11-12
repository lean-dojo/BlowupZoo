/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Word.Higher

public import Euler.Analysis.Parameters.Sobolev.Summation.Blocks

/-!
# Bounded maps on fixed-Sobolev blocks

A fixed bounded linear map `L` multiplies the base Sobolev size and the external word blocks by at
most `‖L‖`, with no dimension factor. Blocks are subadditive under subtraction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Composing with `L` multiplies the base size by at most `‖L‖`. -/
private theorem baseSize_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (x : P) :
    baseSize directions q (L ∘ f) x ≤ ‖L‖ * baseSize directions q f x := by
  unfold baseSize
  rw [mul_sum]
  exact sum_le_sum (fun k _ ↦ wordSum_comp_clm_le directions L f hf k x)

/-- The same external radius and fixed Sobolev order pass through
every fixed continuous linear map, at the cost of its operator norm. -/
theorem block_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (L ∘ f) n x ≤ ‖L‖ * block directions q f n x := by
  unfold block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (L ∘ f) w = L ∘ wordDerivative directions f w :=
    funext (wordDerivative_comp_clm directions L f hf w)
  rw [he]
  exact baseSize_comp_clm_le directions q L _ (wordDerivative_contDiff directions f hf w) x

/-- Composing with a continuous linear map of norm at most `C` multiplies the blocks by at most
`C`. -/
theorem block_comp_clm_le_of_norm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F) {C : ℝ}
    (hL : ‖L‖ ≤ C) (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (L ∘ f) n x ≤ C * block directions q f n x :=
  (block_comp_clm_le directions q L f hf n x).trans
    (mul_le_mul_of_nonneg_right hL (block_nonneg directions q f n x))

/-- Composing with a continuous linear map of norm at most `1` does not increase the blocks. -/
theorem block_comp_clm_le_of_norm_le_one (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1) (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (L ∘ f) n x ≤ block directions q f n x :=
  (block_comp_clm_le_of_norm_le directions q L hL f hf n x).trans_eq (one_mul _)

/-- Blocks are subadditive under subtraction. -/
theorem block_sub_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    block directions q (f - g) n x ≤ block directions q f n x + block directions q g n x := by
  unfold block
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (f - g) w =
      wordDerivative directions f w - wordDerivative directions g w :=
    funext (wordDerivative_sub directions f g hf hg w)
  rw [he]
  exact baseSize_sub_le directions q _ _ (wordDerivative_contDiff directions f hf w)
    (wordDerivative_contDiff directions g hg w) x

end Euler.ParameterWordGevrey
