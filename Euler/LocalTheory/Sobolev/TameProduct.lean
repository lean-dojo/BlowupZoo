/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.Word.Interpolation
public import Euler.LocalTheory.Sobolev.H3.Products

/-!
# Tame products of word derivatives

The higher energy estimates need products of word derivatives bounded tamely:
`‖∂_w uᵢ·∂_v u‖₂ ≤ h3ProductConstant·M·N`, where `M` is a three-word bound and `N` an
`m`-word bound, for `k+l ≤ m+1`. The factor with fewer derivatives is bounded pointwise by
`wordPointBound`, the Sobolev embedding applied to its two next derivatives. Interpolation
between the three-word and `m`-word maxima distributes the orders. The middle cases use the
integration by parts of `Euler.LocalTheory.Sobolev.Word.Interpolation`. This is the tame
form of (5.2) for `H^m`, `m ≥ 3`, in §5.1.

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
  EulerLpTranslation.SmoothL2Field Euler.SmoothSobolev Finset
open scoped ContDiff

/-- The pointwise bound `smoothEmbeddingConstant·∑_{j<3} 3ʲ·wordMaximum (k+j) A` on words of
length `k`. -/
def wordPointBound (A : SmoothL2Field ℝ^3) (k : ℕ) : ℝ :=
  smoothEmbeddingConstant * (∑ j ∈ range 3, (3 : ℝ) ^ j * wordMaximum (k + j) A)

/-- The pointwise word bound is nonnegative. -/
private theorem wordPointBound_nonneg (A : SmoothL2Field ℝ^3) (k : ℕ) : 0 ≤ wordPointBound A k :=
  mul_nonneg smoothEmbeddingConstant_nonneg
    (sum_nonneg (fun j _ ↦ mul_nonneg (by positivity) (wordMaximum_nonneg A _)))

/-- Tame interpolation `wordPointBound A a·wordMaximum b A ≤ 13·smoothEmbeddingConstant·M·N` for
`a+2 ≤ m`, `b ≤ m`, `a+b ≤ m+1`. -/
private theorem wordPointBound_product (A : SmoothL2Field ℝ^3) (m : ℕ) (M N : ℝ)
    (hM : WordBound 3 M A) (hN : WordBound m N A)
    {a b : ℕ} (ha : a + 2 ≤ m) (hb : b ≤ m) (hab : a + b ≤ m + 1) :
    wordPointBound A a * wordMaximum b A ≤ (13 * smoothEmbeddingConstant) * M * N := by
  have hj (j : ℕ) (hjr : j ∈ range 3) :
      wordMaximum (a + j) A * wordMaximum b A ≤ M * N :=
    wordMaximum_product_le A m M N hM hN
      (by have := mem_range.mp hjr; omega) hb (by have := mem_range.mp hjr; omega)
  calc
    _ = smoothEmbeddingConstant *
        (∑ j ∈ range 3, (3 : ℝ) ^ j * (wordMaximum (a + j) A * wordMaximum b A)) := by
      simp only [wordPointBound, sum_mul, mul_assoc]
    _ ≤ smoothEmbeddingConstant * (∑ j ∈ range 3, (3 : ℝ) ^ j * (M * N)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j hjr ↦
        mul_le_mul_of_nonneg_left (hj j hjr) (by positivity))) smoothEmbeddingConstant_nonneg
    _ = _ := by norm_num [sum_range_succ]; ring

/-- Product bound with the pointwise factor on the left. -/
private theorem coordinateProduct_word_left (A : SmoothL2Field ℝ^3) {k l : ℕ}
    (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(coordinateProduct i (wordField A w) (wordField A v)).toLp‖ ≤
      wordPointBound A k * wordMaximum l A := by
  have hs (x : ℝ^3) : ‖(mapField (EuclideanSpace.proj i) (wordField A w)).field x‖ ≤
      wordPointBound A k :=
    (PiLp.norm_apply_le ((wordField A w).field x) i).trans (wordField_pointwise_maximum A w x)
  exact (scalarProduct_norm_left _ _ _ hs).trans (mul_le_mul_of_nonneg_left
    (word_norm_le_maximum A v) (wordPointBound_nonneg A k))

/-- Product bound with the pointwise factor on the right. -/
private theorem coordinateProduct_word_right (A : SmoothL2Field ℝ^3) {k l : ℕ}
    (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(coordinateProduct i (wordField A w) (wordField A v)).toLp‖ ≤
      wordPointBound A l * wordMaximum k A := by
  have h := scalarProduct_norm_right (mapField (EuclideanSpace.proj i) (wordField A w))
    (wordField A v) (wordPointBound A l) (wordField_pointwise_maximum A v)
  have hm : ‖(mapField (EuclideanSpace.proj i) (wordField A w)).toLp‖ ≤ wordMaximum k A :=
    (mapField_norm_le _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_proj_le i) (norm_nonneg _)).trans
      (by simpa only [one_mul] using word_norm_le_maximum A w))
  exact h.trans (mul_le_mul_of_nonneg_left hm (wordPointBound_nonneg A l))

/-- Tame product bound `‖∂_w uᵢ·∂_v u‖₂ ≤ h3ProductConstant·M·N` for `1 ≤ k, l` and
`k+l ≤ m+1`. -/
private theorem coordinateProduct_tame (A : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m) (M N : ℝ)
    (hM : WordBound 3 M A) (hN : WordBound m N A)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ m + 1)
    (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(coordinateProduct i (wordField A w) (wordField A v)).toLp‖ ≤ h3ProductConstant * M * N := by
  by_cases h3 : m = 3
  · subst m
    simpa only [wordField_zero, pow_zero, one_mul] using
      gradient_outer_product A A M N hM hN hk hl (by omega : 0 + k + l ≤ 4)
        (Fin.elim0 : Fin 0 → Fin 3) w v i
  have h4 : 4 ≤ m := by omega
  have hbound : (13 * smoothEmbeddingConstant) * M * N ≤ h3ProductConstant * M * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3ProductConstant_left
      (wordBound_nonneg hM)) (wordBound_nonneg hN)
  rcases le_total k l with h | h
  · exact ((coordinateProduct_word_left A w v i).trans
      (wordPointBound_product A m M N hM hN (by omega) (by omega) hkl)).trans hbound
  · exact ((coordinateProduct_word_right A w v i).trans
      (wordPointBound_product A m M N hM hN (by omega) (by omega) (by omega))).trans hbound

/-- Tame bound for outer word derivatives of products of word derivatives. -/
theorem tame_outer_product (A : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m) (M N : ℝ)
    (hM : WordBound 3 M A) (hN : WordBound m N A)
    {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (horder : n + k + l ≤ m + 1)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(wordField (coordinateProduct i (wordField A w) (wordField A v)) a).toLp‖ ≤
      (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (outer_product_of_splits A A (h3ProductConstant * M * N) (fun _ _ _ _ _ w' v' j ↦
    coordinateProduct_tame A m hm M N hM hN (by omega) (by omega) (by omega) w' v' j)
    a w v i).trans_eq (by ring)

end EulerOrdinarySobolev
