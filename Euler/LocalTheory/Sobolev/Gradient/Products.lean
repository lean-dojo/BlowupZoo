/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Composition.ProductLp
import Euler.LocalTheory.Sobolev.Word.Bounds
import PDE.Analysis.Normed.PiLp.CompareExp

public import Euler.LocalTheory.Sobolev.Gradient.Interpolation
import Euler.LocalTheory.Sobolev.H3.Products

/-!
# H³ products controlled by the velocity gradient

The `H³` energy estimate splits the commutator into products of word derivatives of the
velocity. Every product with total order at most four is bounded in `L²` by `K·N`, times a
power of two for outer derivatives, where `K = ‖∇u‖_∞` and `N` is a three-word bound. The only
middle product is `D²u·D²u`, handled by the cubic testing of
`Euler.LocalTheory.Sobolev.Gradient.Interpolation`. The constant `9 = 3·3` comes from the
three coordinates, each with the factor `3` of
`directional_square_norm`. This is the gradient-controlled form of (5.2) in §5.1. The bound
`‖v‖ ≤ ∑ᵢ ‖vᵢ‖` is LeanPDE's `PiLp.norm_le_sum_norm`.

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
  EulerLpTranslation.SmoothL2Field Euler.GevreyProductLp Finset

/-- A one-word derivative is bounded pointwise by the gradient bound. -/
private theorem firstWord_pointwise_gradient (A : SmoothL2Field ℝ^3) (K : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (w : Fin 1 → Fin 3) (x : ℝ^3) :
    ‖(wordField A w).field x‖ ≤ K := by
  change ‖fderiv ℝ A.field x (basisVector (w 0))‖ ≤ K
  exact ((fderiv ℝ A.field x).le_opNorm _).trans
    (by simpa only [norm_basisVector, mul_one] using hK x)

/-- `‖(∂_w uᵢ)²‖₂ ≤ 3KN` for two-letter words. -/
private theorem secondWord_square_gradient (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    (w : Fin 2 → Fin 3) (i : Fin 3) :
    ‖(scalarProduct (wordField (mapField (EuclideanSpace.proj i) A) w)
      (wordField (mapField (EuclideanSpace.proj i) A) w)).toLp‖ ≤ 3 * K * N := by
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ A.field 0)).trans (hK 0)
  have hb (x : ℝ^3) :
      ‖(wordField (mapField (EuclideanSpace.proj i) A) (Fin.tail w)).field x‖ ≤ K := by
    rw [wordField_map, mapField_field]
    exact (PiLp.norm_apply_le _ i).trans
      (firstWord_pointwise_gradient A K hK (Fin.tail w) x)
  have hs := directional_square_norm
    (wordField (mapField (EuclideanSpace.proj i) A) (Fin.tail w)) (basisVector (w 0)) K hb
  change ‖(scalarProduct (wordField (mapField (EuclideanSpace.proj i) A) w)
      (wordField (mapField (EuclideanSpace.proj i) A) w)).toLp‖ ≤
    3 * K *
        ‖((wordField (mapField (EuclideanSpace.proj i) A) w).directionalField
        (basisVector (w 0))).toLp‖ at hs
  apply hs.trans
  have hn := (wordBound_coordinate hN i) 3 le_rfl (Fin.cons (w 0) w)
  rw [wordField_cons] at hn
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- `‖∂_w uᵢ·∂_v uⱼ‖₂ ≤ 3KN` for two-letter words. -/
private theorem scalar_secondWord_product_gradient (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    (w v : Fin 2 → Fin 3) (i j : Fin 3) :
    ‖(scalarProduct (wordField (mapField (EuclideanSpace.proj i) A) w)
      (wordField (mapField (EuclideanSpace.proj j) A) v)).toLp‖ ≤ 3 * K * N := by
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ A.field 0)).trans (hK 0)
  have hN0 := wordBound_nonneg hN
  exact scalarProduct_norm_of_square_bounds _ _ _ (by positivity)
    (secondWord_square_gradient A K N hK hN w i)
    (secondWord_square_gradient A K N hK hN v j)

/-- `‖(∂_w u)ᵢ·∂_v u‖₂ ≤ 9KN` for two-letter words. -/
private theorem secondWord_product_gradient (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    (w v : Fin 2 → Fin 3) (i : Fin 3) :
    ‖(coordinateProduct i (wordField A w) (wordField A v)).toLp‖ ≤ 9 * K * N := by
  let B := coordinateProduct i (wordField A w) (wordField A v)
  let C := fun j : Fin 3 ↦ scalarProduct
    (wordField (mapField (EuclideanSpace.proj i) A) w)
    (wordField (mapField (EuclideanSpace.proj j) A) v)
  have hc (j : Fin 3) (x : ℝ^3) : (C j).field x = (B.field x) j := by
    simp only [C, B, wordField_map, mapField_field, scalarProduct_field,
      coordinateProduct_field, PiLp.smul_apply, smul_eq_mul]
    rfl
  have hn (j : Fin 3) :
      (eLpNorm (fun x ↦ ‖(C j).field x‖) 2 volume).toReal = ‖(C j).toLp‖ := by
    rw [field_norm, eLpNorm_norm _ (C j).memLp.aestronglyMeasurable]
  have h := (finite_domination (volume : Measure ℝ^3) univ B.field
    B.memLp.aestronglyMeasurable (fun j x ↦ ‖(C j).field x‖)
    (fun j _ ↦ (C j).memLp.norm) (fun x ↦ by
      simp only [hc]
      exact PiLp.norm_le_sum_norm (B.field x))).2
  change ‖B.toLp‖ ≤ 9 * K * N
  rw [field_norm]
  apply h.trans
  simp only [hn]
  calc
    _ ≤ ∑ _j : Fin 3, 3 * K * N := sum_le_sum (fun j _ ↦
      scalar_secondWord_product_gradient A K N hK hN w v i j)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `‖(∂_w u)ᵢ·∂_v u‖₂ ≤ 9KN` for words of lengths `k, l ≥ 1` with `k+l ≤ 4`. -/
private theorem coordinateProduct_gradient (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ 4)
    (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(coordinateProduct i (wordField A w) (wordField A v)).toLp‖ ≤ 9 * K * N := by
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ A.field 0)).trans (hK 0)
  have hN0 := wordBound_nonneg hN
  have hc : K * N ≤ 9 * K * N := by nlinarith [mul_nonneg hK0 hN0]
  by_cases hk1 : k = 1
  · subst k
    have hs (x : ℝ^3) :
        ‖(mapField (EuclideanSpace.proj i) (wordField A w)).field x‖ ≤ K :=
      (PiLp.norm_apply_le _ i).trans (firstWord_pointwise_gradient A K hK w x)
    exact ((scalarProduct_norm_left _ _ K hs).trans
      (mul_le_mul_of_nonneg_left (hN l (by omega) v) hK0)).trans hc
  by_cases hl1 : l = 1
  · subst l
    have hs := scalarProduct_norm_right
      (mapField (EuclideanSpace.proj i) (wordField A w)) (wordField A v) K
      (firstWord_pointwise_gradient A K hK v)
    have hn := (wordBound_coordinate hN i) k (by omega) w
    rw [wordField_map] at hn
    exact (hs.trans (mul_le_mul_of_nonneg_left hn hK0)).trans hc
  have hk2 : k = 2 := by omega
  have hl2 : l = 2 := by omega
  subst k
  subst l
  exact secondWord_product_gradient A K N hK hN w v i

/-- An outer word of length `n` on the product costs a factor `2ⁿ`: the bound is `2ⁿ·9KN` when
`n+k+l ≤ 4`. -/
theorem gradient_tame_outer_product (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (horder : n + k + l ≤ 4)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) (i : Fin 3) :
    ‖(wordField (coordinateProduct i (wordField A w) (wordField A v)) a).toLp‖ ≤
      (2 : ℝ) ^ n * 9 * K * N :=
  (outer_product_of_splits A A (9 * K * N) (fun _ _ _ _ _ w' v' j ↦
    coordinateProduct_gradient A K N hK hN (by omega) (by omega) (by omega) w' v' j)
    a w v i).trans_eq (by ring)

end EulerOrdinarySobolev
