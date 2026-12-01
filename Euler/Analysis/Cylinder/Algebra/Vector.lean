/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Normed.PiLp.CompareExp

public import Euler.Analysis.Cylinder.Algebra.General
import Euler.Analysis.Cylinder.Lifted.GradientSpace
import Euler.Analysis.Cylinder.Algebra.Real
import Euler.Analysis.Cylinder.Sobolev.Basic
import Euler.Analysis.Sobolev.Basic
import Euler.Analysis.Transport.L2.Metric
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Vector-valued fields on the cylinder

Sobolev estimates for fields valued in a Euclidean space `ℝ^q`, reduced to scalar coordinates. A
contraction postcomposed with a field does not increase its Sobolev norm, a vector Sobolev norm is
at most the sum of its coordinate norms, and a scalar-vector product obeys the H⁶ algebra estimate
with constant `q · 5461 · 128 · L`. Here `5461 = ∑_{j ≤ 6} 4^j` is the number of derivative words
through order six in the four cylinder directions. The bound `‖v‖ ≤ ∑ᵢ ‖vᵢ‖` is LeanPDE's
`PiLp.norm_le_sum_norm`.

## Main definitions

* `coordinate`: the i-th coordinate projection `ℝ^q → ℝ`, of operator norm at most one

## Main results

* `postcomp_smooth`: postcomposition by a bounded linear map preserves smoothness of the local lifts
* `postcomp_word_memLp`: postcomposition by a bounded linear map preserves square integrability of
  every word derivative
* `postcomp_sobolevNorm_le_mul`: postcomposing with a linear map of norm at most `C` costs at most
  the factor `C` in the cylinder Sobolev norm: `‖L ∘ f‖_{H^s} ≤ C ‖f‖_{H^s}`
* `vector_cylinder_pointwise_le_H3`: H³ controls a vector field pointwise:
  `‖f x‖ ≤ q · C_emb · ‖f‖_{H³}` for `f` valued in `ℝ^q`
* `vector_sobolevNorm_le_sum_coordinates`: a vector Sobolev norm is at most the sum of its
  coordinate Sobolev norms
* `real_product_word_memLp`: every word derivative through order `q ≥ 5` of a product of two real
  fields is in L²
* `coordinate_smul`: the i-th coordinate of `f • g` is `f` times the i-th coordinate of `g`
* `cylinder_H6_scalar_vector_product`: the H⁶ scalar-vector product estimate
  `‖f • g‖_{H⁶} ≤ q · 5461 · 128 · L · ‖f‖_{H⁶} ‖g‖_{H⁶}` for `g` valued in `ℝ^q`, applied
  coordinatewise from the real algebra estimate

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.VectorCylinder

open MeasureTheory Euler.RealCylinder
open Euler.CylinderSobolev Euler.CylinderAlgebra Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ENNReal NNReal ContDiff

variable (period : ℝ) [Fact (0 < period)]

section Postcomposition
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [Fact (0 < period)] in
/-- Postcomposition by a bounded linear map preserves smoothness of the local lifts. -/
theorem postcomp_smooth (L : F →L[ℝ] G) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (L ∘ f) x) := fun x ↦ L.contDiff.comp (hf x)

/-- Postcomposition by a bounded linear map preserves square integrability of every word derivative.
-/
theorem postcomp_word_memLp {s n : ℕ} (hn : n ≤ s) (L : F →L[ℝ] G)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ s, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (w : Fin n → Fin 4) :
    MemLp (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period) := by
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  exact L.comp_memLp' (hfL2 n hn w)

/-- Postcomposing with a linear map of norm at most `C` costs at most the factor `C` in the
cylinder Sobolev norm: `‖L ∘ f‖_{H^s} ≤ C ‖f‖_{H^s}`. -/
theorem postcomp_sobolevNorm_le_mul (s : ℕ) (L : F →L[ℝ] G) {C : ℝ} (hL : ‖L‖ ≤ C)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ s, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    liftSobolevNorm period s (L ∘ f) ≤ C * liftSobolevNorm period s f := by
  have hC : 0 ≤ C := (norm_nonneg L).trans hL
  unfold liftSobolevNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  have hm := hfL2 n (by have := Finset.mem_range.1 hn; omega) w
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.comp_memLp' hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (L.le_opNorm (iteratedFieldDerivative period w f x)).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) 2
  calc
    _ ≤ (ENNReal.ofReal C *
        eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- A linear map of norm at most one does not increase the cylinder Sobolev norm. -/
theorem postcomp_sobolevNorm_le (s : ℕ) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ s, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    liftSobolevNorm period s (L ∘ f) ≤ liftSobolevNorm period s f := by
  simpa only [one_mul] using postcomp_sobolevNorm_le_mul period s L hL f hf hfL2

end Postcomposition

/-- The i-th coordinate projection `ℝ^q → ℝ`, of operator norm at most one. -/
@[expose] noncomputable def coordinate (q : ℕ) (i : Fin q) : ℝ^q →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Each coordinate projection has operator norm at most one. -/
theorem coordinate_norm_le (q : ℕ) (i : Fin q) : ‖coordinate q i‖ ≤ 1 := by
  apply (coordinate q i).opNorm_le_bound (by norm_num)
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

/-- H³ controls a vector field pointwise: `‖f x‖ ≤ q · C_emb · ‖f‖_{H³}` for `f` valued in `ℝ^q`. -/
theorem vector_cylinder_pointwise_le_H3 (q : ℕ) (f : LiftDomain period → ℝ^q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ ((q : ℝ) * cylinderEmbeddingConstant period) * liftSobolevNorm period 3 f := by
  have hA := PiLp.norm_le_sum_norm (f x)
  have hB (i : Fin q) : ‖f x i‖ ≤
      cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
    have h := real_cylinder_pointwise_le_H3 period (coordinate q i ∘ f)
      (postcomp_smooth period _ f hf) (fun j hj w ↦ postcomp_word_memLp period hj _ f hf hfL2 w) x
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 3 _ (coordinate_norm_le q i) f hf hfL2)
      (cylinderEmbeddingConstant_nonneg period))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) ↦ hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (mul_assoc _ _ _).symm)

omit [Fact (0 < period)] in
/-- The i-th coordinate of a word derivative is the word derivative of the i-th coordinate. -/
private theorem coordinate_word {n : ℕ} (q : ℕ) (i : Fin q) (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ^q) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (x : LiftDomain period) :
    iteratedFieldDerivative period w (coordinate q i ∘ f) x =
      iteratedFieldDerivative period w f x i := by
  rw [iteratedFieldDerivative_postcomp period _ w f hf]
  rfl

/-- The L² seminorm of a vector field is at most the sum of the L² seminorms of its coordinates. -/
private theorem vector_eLpNorm_le_sum_coordinates (q : ℕ) (f : LiftDomain period → ℝ^q)
    (hf : ∀ i : Fin q, MemLp (fun x ↦ f x i) 2 (liftMeasure period)) :
    eLpNorm f 2 (liftMeasure period) ≤
      ∑ i : Fin q, eLpNorm (fun x ↦ f x i) 2 (liftMeasure period) := by
  have hA : eLpNorm f 2 (liftMeasure period) ≤
      eLpNorm (fun x ↦ ∑ i : Fin q, ‖f x i‖) 2 (liftMeasure period) := by
    apply eLpNorm_mono (MemLp.of_eval_piLp hf).aestronglyMeasurable
    intro x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))]
    exact PiLp.norm_le_sum_norm (f x)
  have he : (fun x ↦ ∑ i : Fin q, ‖f x i‖) = ∑ i : Fin q, (fun x ↦ ‖f x i‖) := by
    funext x
    simp
  rw [he] at hA
  have hB := eLpNorm_sum_le (f := fun i : Fin q ↦ fun x ↦ ‖f x i‖)
    (s := Finset.univ) (μ := liftMeasure period)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact (hA.trans hB).trans_eq (Finset.sum_congr rfl fun i _ ↦
    eLpNorm_norm _ (hf i).aestronglyMeasurable)

/-- The L² norm of a word derivative of a vector field is at most the sum over coordinates. -/
private theorem vector_word_L2_le_sum_coordinates {s n : ℕ} (hn : n ≤ s) (q : ℕ) (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ^q) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ i : Fin q, ∀ j ≤ s, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ f)) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      ∑ i : Fin q,
      (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2
        (liftMeasure period)).toReal := by
  have hc (i : Fin q) : MemLp (fun x ↦ iteratedFieldDerivative period w f x i) 2
      (liftMeasure period) := by
    have h := hfL2 i n hn w
    rw [iteratedFieldDerivative_postcomp period _ w f hf] at h
    exact h
  have hA := vector_eLpNorm_le_sum_coordinates period q (iteratedFieldDerivative period w f) hc
  have hfin :
      (∑ i : Fin q, eLpNorm (fun x ↦ iteratedFieldDerivative period w f x i) 2
          (liftMeasure period)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun i _ ↦ (hc i).eLpNorm_ne_top)
  have hB := ENNReal.toReal_mono hfin hA
  rw [ENNReal.toReal_sum (fun i _ ↦ (hc i).eLpNorm_ne_top)] at hB
  have he (i : Fin q) : (fun x ↦ iteratedFieldDerivative period w f x i) =
      iteratedFieldDerivative period w (coordinate q i ∘ f) := by
    funext x
    exact (coordinate_word period q i w f hf x).symm
  simp_rw [he] at hB
  exact hB

/-- A vector Sobolev norm is at most the sum of its coordinate Sobolev norms. -/
theorem vector_sobolevNorm_le_sum_coordinates (q s : ℕ) (f : LiftDomain period → ℝ^q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ i : Fin q, ∀ j ≤ s, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ f)) 2 (liftMeasure period)) :
    liftSobolevNorm period s f ≤ ∑ i : Fin q, liftSobolevNorm period s (coordinate q i ∘ f) := by
  have hA : liftSobolevNorm period s f ≤
      ∑ n ∈ Finset.range (s+1), ∑ w : Fin n → Fin 4, ∑ i : Fin q,
        (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2
            (liftMeasure period)).toReal := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro w _
    exact vector_word_L2_le_sum_coordinates period
        (by have := Finset.mem_range.1 hn; omega) q w f hf hfL2
  apply hA.trans_eq
  calc
    _ = ∑ n ∈ Finset.range (s+1), ∑ i : Fin q, ∑ w : Fin n → Fin 4,
        (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2
            (liftMeasure period)).toReal := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

/-- Every word derivative of the product of two real fields through order `q ≥ 5` is in L². -/
theorem real_product_word_memLp {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2
      (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2
      (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period) := by
  have h := Euler.GeneralCylinderAlgebra.product_word_memLp period hq hn w
    (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj v ↦ by
      rw [complexField_word period v f hf]; exact complexField_memLp period _ (hfL2 j hj v))
    (fun j hj v ↦ by
      rw [complexField_word period v g hg]; exact complexField_memLp period _ (hgL2 j hj v))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_word period w (f * g) (fun x ↦ (hf x).mul (hg x))] at h
  apply h.of_le
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f * g)
      (fun x ↦ (hf x).mul (hg x)))).aestronglyMeasurable)
  filter_upwards [] with x
  exact (Complex.norm_real _).ge

omit [Fact (0 < period)] in
/-- The i-th coordinate of `f • g` is `f` times the i-th coordinate of `g`. -/
theorem coordinate_smul (q : ℕ) (i : Fin q) (f : LiftDomain period → ℝ)
    (g : LiftDomain period → ℝ^q) :
    coordinate q i ∘ (fun x ↦ f x • g x) = f * (coordinate q i ∘ g) := by rfl

/-- The H⁶ scalar-vector product estimate `‖f • g‖_{H⁶} ≤ q · 5461 · 128 · L · ‖f‖_{H⁶} ‖g‖_{H⁶}`
for `g` valued in `ℝ^q`, applied coordinatewise from the real algebra estimate. -/
theorem cylinder_H6_scalar_vector_product (q : ℕ) (f : LiftDomain period → ℝ)
    (g : LiftDomain period → ℝ^q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2
      (liftMeasure period))
    (hgL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2
      (liftMeasure period)) :
    liftSobolevNorm period 6 (fun x ↦ f x • g x) ≤
      ((q : ℝ) * (5461 * 128 * lowDerivativeConstant period)) *
        liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x ↦ f x • g x) x) :=
    fun x ↦ (hf x).smul (hg x)
  have hcomp (i : Fin q) : ∀ j ≤ 6, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ g)) 2 (liftMeasure period) :=
    fun j hj v ↦ postcomp_word_memLp period hj _ g hg hgL2 v
  have hA := vector_sobolevNorm_le_sum_coordinates period q 6 (fun x ↦ f x • g x) hs
    (fun i j hj v ↦ by
      rw [coordinate_smul]
      exact real_product_word_memLp period (by norm_num) hj v f (coordinate q i ∘ g) hf
        (postcomp_smooth period _ g hg) hfL2 (hcomp i))
  have hB (i : Fin q) : liftSobolevNorm period 6 (coordinate q i ∘ (fun x ↦ f x • g x)) ≤
      (5461 * 128 * lowDerivativeConstant period) * liftSobolevNorm period 6 f *
          liftSobolevNorm period 6 g := by
    rw [coordinate_smul]
    have h :=
        real_cylinder_H6_algebra period f (coordinate q i ∘ g) hf
            (postcomp_smooth period _ g hg) hfL2 (hcomp i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 6 _ (coordinate_norm_le q i) g hg hgL2)
      (mul_nonneg (mul_nonneg (by norm_num) (lowDerivativeConstant_nonneg period))
          (liftSobolevNorm_nonneg period 6 f)))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) ↦ hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  have he (q C A B : ℝ) : q*(C*A*B) = (q*C)*A*B := by ring
  exact hA.trans (hC.trans_eq (he _ _ _ _))

end Euler.VectorCylinder

end

end
