/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Sobolev.L4

import Euler.Analysis.Sobolev.Embedding.Smooth
import Euler.LocalTheory.Sobolev.Word.Bounds
public import Euler.LocalTheory.Sobolev.Field.Algebra
import CAS.CEGA

/-!
# H³ product estimates

Products of word derivatives of two fields with total order at most four are bounded in
`L²` by `h3ProductConstant·M·N`, where `M` and `N` are word bounds. When one factor has two
spare derivatives it is bounded pointwise by `H²` point evaluation, at cost
`13·smoothEmbeddingConstant`. The middle case uses the `H¹ × H¹ → L²` estimate of `L4`, at
cost `4(1+3·sobolevConstant)²`. No fourth derivative of an `H³` argument enters. By the Leibniz
rule an outer word derivative of length `n` of such a product costs a factor `2ⁿ`
(`outer_product_of_splits`). These are the product bounds behind (5.2) in §5.1.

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
  EulerLpTranslation.SmoothL2Field Euler.SmoothSobolev EulerMeanCutoffCurl Finset
open scoped ContDiff

/-- The product constant `1 + 13·smoothEmbeddingConstant + 4(1+3·sobolevConstant)²`. -/
def h3ProductConstant : ℝ :=
  1 + 13 * smoothEmbeddingConstant + 4 * (1 + 3 * (sobolevConstant : ℝ)) ^ 2

/-- The product constant is nonnegative. -/
theorem h3ProductConstant_nonneg : 0 ≤ h3ProductConstant := by
  have h := smoothEmbeddingConstant_nonneg
  unfold h3ProductConstant
  positivity

/-- The product constant dominates the point-evaluation cost. -/
theorem h3ProductConstant_left : 13 * smoothEmbeddingConstant ≤ h3ProductConstant := by cas

/-- The product constant dominates the `H¹ × H¹` cost. -/
private theorem h3ProductConstant_middle :
    4 * (1 + 3 * (sobolevConstant : ℝ)) ^ 2 ≤ h3ProductConstant := by
  unfold h3ProductConstant
  nlinarith [smoothEmbeddingConstant_nonneg]

/-- `H¹ × H¹ → L²` product estimate for a scalar and a vector smooth field. -/
private theorem scalarProduct_h1_bound (A : SmoothL2Field ℝ) (B : SmoothL2Field ℝ^3) :
    ‖(scalarProduct A B).toLp‖ ≤
      4 * (‖A.toLp‖ + (sobolevConstant : ℝ) * ‖A.derivative.toLp‖) *
        (‖B.toLp‖ + (sobolevConstant : ℝ) * ‖B.derivative.toLp‖) := by
  have h := (smooth_product_h1 A.field B.field A.smooth B.smooth
    A.memLp B.memLp A.derivative.memLp B.derivative.memLp).2
  have he : (scalarProduct A B).field = fun x ↦ A.field x • B.field x :=
    funext (scalarProduct_field A B)
  rw [← he] at h
  change lpNorm (scalarProduct A B).field 2 volume ≤
    4 * (lpNorm A.field 2 volume + (sobolevConstant : ℝ) * lpNorm A.derivative.field 2 volume) *
      (lpNorm B.field 2 volume + (sobolevConstant : ℝ) * lpNorm B.derivative.field 2 volume) at h
  rw [field_lpNorm (scalarProduct A B), field_lpNorm A, field_lpNorm A.derivative,
    field_lpNorm B, field_lpNorm B.derivative] at h
  exact h

/-- `‖AᵢB‖₂ ≤ h3ProductConstant·M·N` with a two-word bound on `A` and an `L²` bound on `B`. -/
private theorem coordinateProduct_h2_left (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 2 M A) (hB : WordBound 0 N B) (i : Fin 3) :
    ‖(coordinateProduct i A B).toLp‖ ≤ h3ProductConstant * M * N := by
  have hs (x : ℝ^3) : ‖(mapField (EuclideanSpace.proj i) A).field x‖ ≤
      (13 * smoothEmbeddingConstant) * M :=
    (PiLp.norm_apply_le (A.field x) i).trans (wordBound_pointwise hA x)
  have h := scalarProduct_norm_left (mapField (EuclideanSpace.proj i) A) B _ hs
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (wordBound_toLp hB)
    (mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg)
      (wordBound_nonneg hA))).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3ProductConstant_left (wordBound_nonneg hA)) (wordBound_nonneg hB)

/-- `‖AᵢB‖₂ ≤ h3ProductConstant·M·N` with an `L²` bound on `A` and a two-word bound on `B`. -/
private theorem coordinateProduct_h2_right (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 0 M A) (hB : WordBound 2 N B) (i : Fin 3) :
    ‖(coordinateProduct i A B).toLp‖ ≤ h3ProductConstant * M * N := by
  have h := scalarProduct_norm_right (mapField (EuclideanSpace.proj i) A) B _
    (wordBound_pointwise hB)
  have hm := wordBound_toLp (wordBound_coordinate hA i)
  apply h.trans
  calc
    _ ≤ ((13 * smoothEmbeddingConstant) * N) * M := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg) (wordBound_nonneg hB))
    _ = (13 * smoothEmbeddingConstant) * M * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3ProductConstant_left (wordBound_nonneg hA))
          (wordBound_nonneg hB)

/-- `‖AᵢB‖₂ ≤ h3ProductConstant·M·N` with one-word bounds on both factors. -/
private theorem coordinateProduct_h1 (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 1 M A) (hB : WordBound 1 N B) (i : Fin 3) :
    ‖(coordinateProduct i A B).toLp‖ ≤ h3ProductConstant * M * N := by
  have ha := wordBound_coordinate hA i
  have h := scalarProduct_h1_bound (mapField (EuclideanSpace.proj i) A) B
  have hc : 0 ≤ (sobolevConstant : ℝ) := sobolevConstant.coe_nonneg
  have hleft := add_le_add (wordBound_toLp ha)
    (mul_le_mul_of_nonneg_left (wordBound_derivative ha le_rfl) hc)
  have hright := add_le_add (wordBound_toLp hB)
    (mul_le_mul_of_nonneg_left (wordBound_derivative hB le_rfl) hc)
  apply h.trans
  calc
    _ ≤ 4 * (M + (sobolevConstant : ℝ) * (3 * M)) * (N + (sobolevConstant : ℝ) * (3 * N)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hleft (by norm_num)) hright
        (add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))
        (mul_nonneg (by norm_num) (add_nonneg (wordBound_nonneg hA)
          (mul_nonneg hc (mul_nonneg (by norm_num) (wordBound_nonneg hA)))))
    _ = (4 * (1 + 3 * (sobolevConstant : ℝ)) ^ 2) * M * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3ProductConstant_middle (wordBound_nonneg hA))
          (wordBound_nonneg hB)

/-- Product of word derivatives with two spare derivatives on one side or one on each side. -/
private theorem coordinateProduct_mixed (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    {s t k l : ℕ} (hA : WordBound s M A) (hB : WordBound t N B)
    (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3)
    (hmargin : (k + 2 ≤ s ∧ l ≤ t) ∨ (k ≤ s ∧ l + 2 ≤ t) ∨ (k + 1 ≤ s ∧ l + 1 ≤ t)) :
    ‖(coordinateProduct i (wordField A w) (wordField B v)).toLp‖ ≤ h3ProductConstant * M * N := by
  rcases hmargin with h | h | h
  · exact coordinateProduct_h2_left _ _ M N
      (wordBound_wordField (wordBound_mono hA h.1) w)
      (wordBound_wordField (wordBound_mono hB (by simpa only [Nat.add_zero] using h.2)) v) i
  · exact coordinateProduct_h2_right _ _ M N
      (wordBound_wordField (wordBound_mono hA (by simpa only [Nat.add_zero] using h.1)) w)
      (wordBound_wordField (wordBound_mono hB h.2) v) i
  · exact coordinateProduct_h1 _ _ M N
      (wordBound_wordField (wordBound_mono hA h.1) w)
      (wordBound_wordField (wordBound_mono hB h.2) v) i

/-- Product rule for `∂ⱼ(AᵢB)`. -/
private theorem coordinateProduct_directional (A B : SmoothL2Field ℝ^3) (i j : Fin 3) :
    (coordinateProduct i A B).directionalField (basisVector j) =
      addField (coordinateProduct i (A.directionalField (basisVector j)) B)
        (coordinateProduct i A (B.directionalField (basisVector j))) := by
  have hm : (mapField (EuclideanSpace.proj i) A).directionalField (basisVector j) =
      mapField (EuclideanSpace.proj i) (A.directionalField (basisVector j)) := by
    simpa only [wordField_cons, wordField_zero] using
      wordField_map (EuclideanSpace.proj i) A (Fin.cons j Fin.elim0)
  unfold coordinateProduct
  rw [scalarProduct_directional, hm]

/-- Leibniz recurrence for an outer word derivative of a product of word derivatives. -/
theorem word_coordinateProduct_recurrence (A B : SmoothL2Field ℝ^3)
    {n k l : ℕ} (a : Fin (n + 1) → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    wordField (coordinateProduct i (wordField A w) (wordField B v)) a =
      addField
        (wordField (coordinateProduct i (wordField A (Fin.cons (a (Fin.last n)) w)) (wordField B v))
            (Fin.init a))
        (wordField (coordinateProduct i (wordField A w) (wordField B (Fin.cons (a (Fin.last n)) v)))
            (Fin.init a)) := by
  conv_lhs =>
      rw [← Fin.snoc_init_self a, wordField_snoc, coordinateProduct_directional, wordField_add]
  simp only [wordField_cons]

/-- Leibniz bound for outer word derivatives of a product: if every product of a `k'`-word
derivative of `A` and an `l'`-word derivative of `B` with `k ≤ k'`, `l ≤ l'` and
`k' + l' = n + k + l` has `L²` norm at most `C`, then every outer word derivative of length `n` of
the product of a `k`-word derivative of `A` and an `l`-word derivative of `B` has `L²` norm at
most `2ⁿ·C`. -/
theorem outer_product_of_splits (A B : SmoothL2Field ℝ^3) (C : ℝ) {n k l : ℕ}
    (hsplit : ∀ k' l', k ≤ k' → l ≤ l' → k' + l' = n + k + l →
      ∀ (w : Fin k' → Fin 3) (v : Fin l' → Fin 3) (i : Fin 3),
        ‖(coordinateProduct i (wordField A w) (wordField B v)).toLp‖ ≤ C)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(wordField (coordinateProduct i (wordField A w) (wordField B v)) a).toLp‖ ≤
      (2 : ℝ) ^ n * C := by
  induction n generalizing k l with
  | zero =>
    simpa only [wordField_zero, pow_zero, one_mul] using
      hsplit k l le_rfl le_rfl (by omega) w v i
  | succ n ih =>
    rw [word_coordinateProduct_recurrence, toLp_addField]
    apply (norm_add_le _ _).trans
    have h1 := ih (k := k + 1) (l := l)
      (fun k' l' _ _ _ ↦ hsplit k' l' (by omega) (by omega) (by omega))
      (Fin.init a) (Fin.cons (a (Fin.last n)) w) v
    have h2 := ih (k := k) (l := l + 1)
      (fun k' l' _ _ _ ↦ hsplit k' l' (by omega) (by omega) (by omega))
      (Fin.init a) w (Fin.cons (a (Fin.last n)) v)
    exact (add_le_add h1 h2).trans_eq (by rw [pow_succ]; ring)

/-- Outer word derivatives of products of words of length at least one, total order at most
four, under three-word bounds on both fields. -/
theorem gradient_outer_product (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 3 M A) (hB : WordBound 3 N B)
    {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (horder : n + k + l ≤ 4)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(wordField (coordinateProduct i (wordField A w) (wordField B v)) a).toLp‖ ≤
      (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (outer_product_of_splits A B (h3ProductConstant * M * N)
    (fun _ _ _ _ _ w' v' j ↦ coordinateProduct_mixed A B M N hA hB w' v' j (by omega))
    a w v i).trans_eq (by ring)

/-- Outer word derivatives of products with at most three derivatives on `A` and total order at
most four, under a three-word bound on `A` and a four-word bound on `B`. -/
theorem source_outer_product (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 3 M A) (hB : WordBound 4 N B)
    {n k l : ℕ} (hk : n + k ≤ 3) (horder : n + k + l ≤ 4)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(wordField (coordinateProduct i (wordField A w) (wordField B v)) a).toLp‖ ≤
      (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (outer_product_of_splits A B (h3ProductConstant * M * N)
    (fun _ _ _ _ _ w' v' j ↦ coordinateProduct_mixed A B M N hA hB w' v' j (by omega))
    a w v i).trans_eq (by ring)

end EulerOrdinarySobolev
