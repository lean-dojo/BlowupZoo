/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Algebra.Real

import Euler.Analysis.Energy.Weighted.Convolution
public import Euler.Analysis.Sobolev.Products.HighOrder.H6NonlinearProduct

/-!
# The shifted `H⁶` bound for the transport source

In the weighted estimate of §3.6 the transport source `b · ∇e` puts one derivative on `e`, and the
loss is paid by the weight `n wₙ` behind `Yₘ`. At word level, the external order `n` block of the
transport source is bounded by the binomial convolution of the blocks of `b` with the order `n + 1`
blocks of `e`, with the fixed `H⁶` product constant. Summed against the Gevrey weights, every
velocity derivative stays at or below the cutoff `N`, so there is no loss from `N` to `N + 1` in the
cutoff.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.H6Nonlinear

open MeasureTheory Euler.CylinderSobolev Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives Euler.VectorCylinder Euler.JetProductBounds Euler.PacketWeights
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section FiniteSums
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
/-- Every derivative word of the zero field is zero. -/
theorem word_zero {n : ℕ} (w : Fin n → Fin 4) :
    iteratedFieldDerivative period w (0 : LiftDomain period → F) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih]
    ext x
    change fderiv ℝ (fun _ : LiftTangent ↦ (0 : F)) 0 _ = 0
    simp

/-- The word Sobolev norm of the zero field is zero. -/
@[simp] private theorem wordSobolevNorm_zero_field (q n : ℕ) :
    wordSobolevNorm period q n (0 : LiftDomain period → F) = 0 := by
  simp [wordSobolevNorm, liftSobolevNorm, word_zero]

omit [Fact (0 < period)] in
/-- A finite sum of smooth lifted fields is smooth. -/
private theorem smooth_sum {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (∑ i ∈ s, f i) x) := by
  intro x
  have he : localFieldLift period (∑ i ∈ s, f i) x =
      fun y ↦ ∑ i ∈ s, localFieldLift period (f i) x y := by
    funext y
    simp [localFieldLift]
  rw [he]
  exact ContDiff.sum (fun i hi ↦ hf i hi x)

omit [Fact (0 < period)] in
/-- Each derivative word of a finite sum of smooth fields is the sum of the words. -/
theorem word_sum {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    {n : ℕ} (w : Fin n → Fin 4) :
    iteratedFieldDerivative period w (∑ i ∈ s, f i) =
      ∑ i ∈ s, iteratedFieldDerivative period w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [word_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      word_add period w (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self ..))
        (smooth_sum period s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- A finite sum of fields with all words in `L²` has all words in `L²`. -/
private theorem sum_all_memLp {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    (hfL2 : ∀ i ∈ s, ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (f i)) 2 (liftMeasure period)) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (∑ i ∈ s, f i)) 2 (liftMeasure period) := by
  intro j w
  rw [word_sum period s f hf w]
  exact memLp_finsetSum' s (fun i hi ↦ hfL2 i hi j w)

/-- The word Sobolev norm of a finite sum is at most the sum of the norms. -/
theorem wordSobolevNorm_sum_le {α : Type*} (s : Finset α) (q n : ℕ)
    (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    (hfL2 : ∀ i ∈ s, ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (f i)) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wordSobolevNorm period q n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wordSobolevNorm_add_le period q n (f a) (∑ i ∈ s, f i)
      (hf a (Finset.mem_insert_self ..))
          (smooth_sum period s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hfL2 a (Finset.mem_insert_self ..)) (sum_all_memLp period s f
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfL2 i (Finset.mem_insert_of_mem hi)))).trans
      (add_le_add le_rfl (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfL2 i (Finset.mem_insert_of_mem hi))))

end FiniteSums

section Postcomposition
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposing with a linear map of norm at most `C` costs at most the factor `C` in the word
Sobolev norm. -/
theorem wordSobolevNorm_postcomp_le_mul (q n : ℕ) (L : F →L[ℝ] G) {C : ℝ} (hL : ‖L‖ ≤ C)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (L ∘ f) ≤ C * wordSobolevNorm period q n f := by
  unfold wordSobolevNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Euler.RealCylinder.iteratedFieldDerivative_postcomp period L w f hf]
  exact postcomp_sobolevNorm_le_mul period q L hL _ (iteratedFieldDerivative_smooth period w f hf)
    (fun j _ v ↦ word_all_memLp period w f hfL2 j v)

/-- Postcomposing with a contraction does not increase the word Sobolev norm. -/
theorem wordSobolevNorm_postcomp_le (q n : ℕ) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (L ∘ f) ≤ wordSobolevNorm period q n f := by
  simpa only [one_mul] using wordSobolevNorm_postcomp_le_mul period q n L hL f hf hfL2

end Postcomposition

/-- Transport in the four cylinder coordinates; angle is the first coordinate. -/
@[expose] def transportField (q : ℕ) (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^q) :
    LiftDomain period → ℝ^q :=
  ∑ i : Fin 4, (fun x ↦ b x i • fieldDerivative period (standardDirection i) e x)

omit [Fact (0 < period)] in
/-- Classical transport of smooth cylinder fields is smooth. -/
theorem transportField_smooth (b : LiftDomain period → ℝ^4)
    (g : LiftDomain period → ℝ^3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportField period 3 b g) x) := by
  apply smooth_sum period Finset.univ
  intro i _ x
  exact (postcomp_smooth period (coordinate 4 i) b hb x).smul
      (fieldDerivative_smooth period _ g hg x)

/-- The transport source has a single derivative on the transported `Hˢ` block, given a Leibniz
bound with constant `C` for scalar-vector products in `Hˢ`. -/
theorem transport_wordSobolevNorm_bound_of_product (s q n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hprod : ∀ (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^q),
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) →
      (∀ j, ∀ w : Fin j → Fin 4,
        MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) →
      (∀ j, ∀ w : Fin j → Fin 4,
        MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) →
      wordSobolevNorm period s n (fun x ↦ f x • g x) ≤
        C * leibnizConvolution
          (fun l ↦ wordSobolevNorm period s l f) (fun l ↦ wordSobolevNorm period s l g) n)
    (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period s n (transportField period q b e) ≤
      C * leibnizConvolution
        (fun l ↦ wordSobolevNorm period s l b) (fun l ↦ wordSobolevNorm period s (l + 1) e) n :=
          by
  have hbi (i : Fin 4) := postcomp_smooth period (coordinate 4 i) b hb
  have hbiL2 (i : Fin 4) : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (coordinate 4 i ∘ b)) 2 (liftMeasure period) :=
    fun j w ↦ postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v ↦ hbL2 r v) w
  have hs := wordSobolevNorm_sum_le period Finset.univ s n
    (fun i x ↦ b x i • fieldDerivative period (standardDirection i) e x)
    (fun i _ x ↦ (hbi i x).smul (fieldDerivative_smooth period _ e he x))
    (fun i _ ↦ product_all_memLp period q (coordinate 4 i ∘ b) _ (hbi i)
      (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i))
  apply hs.trans
  calc
    _ ≤ ∑ i : Fin 4, C * leibnizConvolution
        (fun l ↦ wordSobolevNorm period s l b)
        (fun l ↦ wordSobolevNorm period s l (fieldDerivative period (standardDirection i) e)) n :=
            by
      apply Finset.sum_le_sum
      intro i _
      have hp := hprod n (coordinate 4 i ∘ b) _ (hbi i)
        (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i)
      apply hp.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (wordSobolevNorm_postcomp_le period s l (coordinate 4 i)
                (coordinate_norm_le 4 i) b hb hbL2)
          (Nat.cast_nonneg _)) (wordSobolevNorm_nonneg period s (n-l) _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_leibnizConvolution_right]
      simp_rw [← wordSobolevNorm_succ]

/-- The transport source has a single derivative on the transported H⁶ block. -/
private theorem transport_wordSobolevNorm_bound (q n : ℕ)
    (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 6 n (transportField period q b e) ≤
      productConstant period q * leibnizConvolution
        (fun l ↦ wordSobolevNorm period 6 l b) (fun l ↦ wordSobolevNorm period 6 (l + 1) e) n :=
  transport_wordSobolevNorm_bound_of_product period 6 q n _ (productConstant_nonneg period q)
    (product_wordSobolevNorm_bound period q) b e hb he hbL2 heL2

/-- Weighted bound for the transport source with every velocity derivative at or below the
cutoff `N`. -/
theorem transport_shifted_weighted_bound (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range N, ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
      wordSobolevNorm period 6 n (transportField period q b e)) ≤
      productConstant period q *
        (∑ l ∈ Finset.range (N+1), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ Finset.range (N+1), (j : ℝ) * weight ρ j * wordSobolevNorm period 6 j e) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
        (productConstant period q * leibnizConvolution
          (fun l ↦ wordSobolevNorm period 6 l b) (fun l ↦ wordSobolevNorm period 6 (l + 1) e)
                n) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left
          (transport_wordSobolevNorm_bound period q n b e hb he hbL2 heL2)
        (mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le)
    _ = productConstant period q * (∑ n ∈ Finset.range N, ∑ l ∈ Finset.range (n+1),
        ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * (n.choose l : ℝ) *
          wordSobolevNorm period 6 l b * wordSobolevNorm period 6 (n-l+1) e) := by
      simp only [leibnizConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (Euler.WeightedConvolution.shifted_source_sum ρ hρ N
          (fun l ↦ wordSobolevNorm period 6 l b) (fun l ↦ wordSobolevNorm period 6 l e)
          (fun l ↦ wordSobolevNorm_nonneg period 6 l b)
              (fun l ↦ wordSobolevNorm_nonneg period 6 l e))
        (productConstant_nonneg period q)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end Euler.H6Nonlinear
