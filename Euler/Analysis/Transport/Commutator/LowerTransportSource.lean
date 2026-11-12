/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Commutator.ExternalTransportCommutator

/-!
# Transport source bounds at base `H⁵`

The transport source `b · ∇e` measured with fixed Sobolev index `5` and external words of
length `n`. One external derivative is traded for one fixed index, so the `H⁵` source at
order `n` is bounded through `H⁶` velocity jets at the same order, without an external
derivative loss. This is the input to the pressure estimates.

## Main definitions

* `Euler.H6Nonlinear.lowerProductConstant`: the `H⁵` scalar-vector product constant.

## Main results

* `Euler.H6Nonlinear.lower_word_shift_le`: the `H⁵` norm at order `n + 1` is at most `5460`
  times the `H⁶` norm at order `n`.
* `Euler.H6Nonlinear.transport_lower_no_loss`: the `H⁵` transport source bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.H6Nonlinear

open MeasureTheory Euler.CylinderSobolev Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives Euler.JetProductBounds Euler.ExternalTransportCommutator
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The `H⁵` product constant `d · C₅` for a scalar times a field with `d` components. -/
def lowerProductConstant (d : ℕ) : ℝ :=
  (d : ℝ) * Euler.GeneralCylinderAlgebra.algebraConstant period 5

/-- The H⁵ product constant is nonnegative. -/
theorem lowerProductConstant_nonneg (d : ℕ) : 0 ≤ lowerProductConstant period d :=
  mul_nonneg (Nat.cast_nonneg d) (Euler.GeneralCylinderAlgebra.algebraConstant_nonneg period 5)

/-- Leibniz rule for external derivatives of a scalar-vector product at base `H⁵`. -/
private theorem product_wordH5Norm_bound (q n : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (fun x ↦ f x • g x) ≤
      lowerProductConstant period q * leibnizConvolution
        (fun l ↦ wordSobolevNorm period 5 l f) (fun l ↦ wordSobolevNorm period 5 l g) n :=
  product_wordSobolevNorm_bound_of_zero period 5 q _ (fun f g hf hg hfL2 hgL2 ↦ by
    simpa [leibnizConvolution, lowerProductConstant, mul_assoc] using
      Euler.GeneralCylinderAlgebra.cylinder_Hq_scalar_vector_product period (by norm_num : 5 ≤ 5)
        q f g hf hg (fun j _ w ↦ hfL2 j w) (fun j _ w ↦ hgL2 j w)) n f g hf hg hfL2 hgL2

/-- One fixed coordinate derivative in `H⁵` is controlled by the `H⁶` norm, with constant
`1365 = ∑_{r ≤ 5} 4ʳ`. -/
theorem derivative_H5_le_H6 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : LiftDomain period → F) :
    liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤ 1365 *
      liftSobolevNorm period 6 f := by
  have h : liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤
      ∑ r ∈ Finset.range (5+1), ∑ _w : Fin r → Fin 4, liftSobolevNorm period 6 f := by
    apply Finset.sum_le_sum
    intro r hr
    apply Finset.sum_le_sum
    intro w _
    obtain ⟨v, hv⟩ := iteratedFieldDerivative_comp_exists period w (fun _ : Fin 1 ↦ i) f
    change (eLpNorm
          (iteratedFieldDerivative period w (iteratedFieldDerivative period (fun _ : Fin 1 ↦ i) f))
          2 (liftMeasure period)).toReal ≤ _
    rw [hv]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.mp hr; omega) v f
  apply h.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Finset.sum_range_succ]
  ring

/-- Raising the external order by one and lowering the fixed index by one costs a factor
`5460` and no higher Sobolev norm. -/
private theorem lower_word_shift_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    wordSobolevNorm period 5 (n+1) f ≤ 5460 * wordSobolevNorm period 6 n f := by
  rw [wordSobolevNorm_succ]
  unfold wordSobolevNorm
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
    derivative_H5_le_H6 period i (iteratedFieldDerivative period w f))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have he : (∑ i : Fin 4, liftSobolevNorm period 5
      (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f))) =
      ∑ i : Fin 4,
          liftSobolevNorm period 5
          (fieldDerivative period (standardDirection i) (iteratedFieldDerivative period w f)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [word_derivative_comm period w (standardDirection i) f hf]
  rw [he]
  exact h.trans_eq (by ring)

/-- Monotonicity in the fixed Sobolev index, at every external word order. -/
private theorem wordSobolevNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℕ} (hpq : p ≤ q) (n : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period p n f ≤ wordSobolevNorm period q n f :=
  Finset.sum_le_sum fun _ _ ↦ liftSobolevNorm_mono period hpq _

/-- Leibniz bound for the transport source `b · ∇e` at base `H⁵`. -/
private theorem transport_wordH5Norm_bound (q n : ℕ)
    (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (transportField period q b e) ≤
      lowerProductConstant period q * leibnizConvolution
        (fun l ↦ wordSobolevNorm period 5 l b)
        (fun l ↦ wordSobolevNorm period 5 (l + 1) e) n :=
  transport_wordSobolevNorm_bound_of_product period 5 q n _ (lowerProductConstant_nonneg period q)
    (product_wordH5Norm_bound period q) b e hb he hbL2 heL2

/-- The `H⁵` transport source uses only `H⁶` jets at the same external order. -/
theorem transport_lower_no_loss (n : ℕ)
    (b : LiftDomain period → ℝ^4) (e : LiftDomain period → ℝ^3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (transportField period 3 b e) ≤
      (5460 * lowerProductConstant period 3) * leibnizConvolution
        (fun l ↦ wordSobolevNorm period 6 l b) (fun l ↦ wordSobolevNorm period 6 l e) n := by
  apply (transport_wordH5Norm_bound period 3 n b e hb he hbL heL).trans
  have hconv : leibnizConvolution (fun l ↦ wordSobolevNorm period 5 l b)
      (fun l ↦ wordSobolevNorm period 5 (l+1) e) n ≤
      5460 *
          leibnizConvolution (fun l ↦ wordSobolevNorm period 6 l b)
          (fun l ↦ wordSobolevNorm period 6 l e) n := by
    unfold leibnizConvolution
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_left (wordSobolevNorm_mono period (by norm_num : 5 ≤ 6) l b)
            (Nat.cast_nonneg (n.choose l)))
      (lower_word_shift_le period (n-l) e he) (wordSobolevNorm_nonneg period 5 (n-l+1) e)
      (mul_nonneg (Nat.cast_nonneg (n.choose l)) (wordSobolevNorm_nonneg period 6 l b))
    exact h.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hconv (lowerProductConstant_nonneg period 3)).trans_eq (by ring)

end Euler.H6Nonlinear
