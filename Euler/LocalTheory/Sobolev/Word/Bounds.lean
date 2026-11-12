/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.DerivativeNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.LocalTheory.Sobolev.SmoothWords
import Euler.Analysis.Gevrey.Composition.ProductLp

/-!
# Finite-order bounds for word derivatives

A word bound `M` at order `s` controls every jet of order `n ≤ s` by `3ⁿ·M`, since the `n`-th
jet is a sum over the `3ⁿ` words of length `n`. Word bounds are monotone in the order and
are preserved by contractions on values, in particular by coordinate projections. Point
evaluation of `H²` in `ℝ³` gives `|A(x)| ≤ 13·smoothEmbeddingConstant·M` under a two-word
bound, with `13 = 1+3+9`. These are the bookkeeping bounds for the energies of §5.1.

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

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.ParameterWordGevrey Euler.GevreyProductLp
  Euler.Sobolev Euler.SmoothSobolev Finset
open scoped ContDiff ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The `n`-th jet norm is at most the sum of the word norms of length `n`. -/
theorem jet_norm_le_word_sum (A : SmoothL2Field V) (n : ℕ) :
    ‖A.jetLp n‖ ≤ ∑ w : Fin n → Fin 3, ‖(wordField A w).toLp‖ := by
  let H : (Fin n → Fin 3) → ℝ^3 → ℝ := fun w x ↦ ‖(wordField A w).field x‖
  have hn (w : Fin n → Fin 3) : (eLpNorm (H w) 2 volume).toReal = ‖(wordField A w).toLp‖ := by
    rw [field_norm, eLpNorm_norm _ (wordField A w).memLp.aestronglyMeasurable]
  have h := (finite_domination (volume : Measure ℝ^3) univ (iteratedFDeriv ℝ n A.field)
    (A.integrable n).aestronglyMeasurable H (fun w _ ↦ (wordField A w).memLp.norm) ?_).2
  · simpa only [norm_jetLp, hn] using h
  · intro x
    have hb := Euler.SobolevDerivativeNorm.multilinear_norm_le_coordinate_sum 3 n
      (iteratedFDeriv ℝ n A.field x)
    simpa only [H, wordField_field, wordDerivative, basisVector] using hb

/-- A word bound at order `s` is one at every lower order. -/
theorem wordBound_mono {s r : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) (hrs : r ≤ s) : WordBound r M A :=
  fun n hn w ↦ h n (hn.trans hrs) w

/-- A word bound is nonnegative. -/
theorem wordBound_nonneg {s : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) : 0 ≤ M :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le s) Fin.elim0)

/-- `‖∇ⁿA‖₂ ≤ 3ⁿ·M` under an `s`-word bound with `n ≤ s`. -/
theorem wordBound_jet_norm {s n : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) (hn : n ≤ s) : ‖A.jetLp n‖ ≤ (3 : ℝ) ^ n * M := by
  apply (jet_norm_le_word_sum A n).trans
  calc
    _ ≤ ∑ _w : Fin n → Fin 3, M := sum_le_sum (fun w _ ↦ h n hn w)
    _ = _ := by simp

/-- `‖A‖₂ ≤ M` under any word bound. -/
theorem wordBound_toLp {s : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) : ‖A.toLp‖ ≤ M :=
  h 0 (Nat.zero_le s) Fin.elim0

/-- `‖∇A‖₂ ≤ 3M` under a word bound of order at least one. -/
theorem wordBound_derivative {s : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) (hs : 1 ≤ s) : ‖A.derivative.toLp‖ ≤ 3 * M := by
  have hb := wordBound_jet_norm h hs
  simpa only [← norm_jetLp_zero A.derivative, norm_derivative_jetLp, pow_one] using hb

/-- A map of norm at most one on values preserves word bounds. -/
private theorem wordBound_map {s : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound s M A) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    WordBound s M (mapField L A) := by
  intro n hn w
  rw [wordField_map]
  exact (mapField_norm_le L _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using h n hn w))

/-- The `lpNorm` of the pointwise field is the `L²` norm. -/
theorem field_lpNorm (A : SmoothL2Field V) : lpNorm A.field 2 volume = ‖A.toLp‖ := by
  rw [field_norm, toReal_eLpNorm]

/-- Point evaluation `|A(x)| ≤ smoothEmbeddingConstant·∑_{j<3} ‖∇ʲA‖₂`. -/
theorem real_pointwise_H2 (A : SmoothL2Field ℝ^3) (x : ℝ^3) :
    ‖A.field x‖ ≤ smoothEmbeddingConstant * (∑ j ∈ range 3, ‖A.jetLp j‖) := by
  have hb := smooth_pointwise_le_H2 (complexify 3 ∘ A.field)
    ((complexify 3).contDiff.comp A.smooth)
    (fun j _ ↦ complexification_tensor_memLp 3 j A.field A.smooth (A.integrable j)) x
  rw [Function.comp_apply, (complexify 3).norm_map,
    complexification_sobolevNorm 3 2 A.field A.smooth] at hb
  simpa only [realTensorSobolevNorm, norm_jetLp] using hb

/-- `|A(x)| ≤ 13·smoothEmbeddingConstant·M` under a two-word bound. -/
theorem wordBound_pointwise {M : ℝ} {A : SmoothL2Field ℝ^3}
    (h : WordBound 2 M A) (x : ℝ^3) : ‖A.field x‖ ≤ (13 * smoothEmbeddingConstant) * M := by
  apply (real_pointwise_H2 A x).trans
  have hh : (∑ j ∈ range 3, ‖A.jetLp j‖) ≤ 13 * M := by
    calc
      _ ≤ ∑ j ∈ range 3, (3 : ℝ) ^ j * M := sum_le_sum
        (fun j hj ↦ wordBound_jet_norm h (by have := mem_range.mp hj; omega))
      _ = _ := by norm_num [sum_range_succ]; ring
  exact (mul_le_mul_of_nonneg_left hh smoothEmbeddingConstant_nonneg).trans_eq (by ring)

/-- Coordinates inherit word bounds. -/
theorem wordBound_coordinate {s : ℕ} {M : ℝ} {A : SmoothL2Field ℝ^3}
    (h : WordBound s M A) (i : Fin 3) :
    WordBound s M (mapField (EuclideanSpace.proj i) A) :=
  wordBound_map h _ (norm_proj_le i)

end EulerOrdinarySobolev
