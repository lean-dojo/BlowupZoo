/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Products.HighOrder.H6NonlinearProduct

import Euler.Analysis.Cylinder.Algebra.Vector
public import Euler.Analysis.Sobolev.Products.Mixed.Word

/-!
# The base scalar commutator

For a scalar coefficient `f` and a vector field `g` on the lifted cylinder, the commutator
`D^w(f g) − f D^w g` of a derivative word of length `n ≤ 6` contains no top-order derivative of `g`.
`scalarCommutator_recurrence` isolates one derivative of `f` at each step. Iterating it and applying
the mixed H⁵ product estimate gives the bound `(2ⁿ − 1)·mixedConstant·(∑ᵢ ‖∂ᵢ f‖_{H⁵})·‖g‖_{H⁵}`.
`gradientFiveNorm f` is the sum of the H⁵ norms of the four first derivatives of `f`.

## Main definitions

* `gradientFiveNorm`: the sum `∑ᵢ ‖∂ᵢ f‖_{H⁵}` of the H⁵ norms of the four first derivatives
* `scalarCommutator`: the commutator `D^w(f g) − f D^w g` of a derivative word with multiplication
  by a scalar

## Main results

* `derivative_le_gradientFiveNorm`: each first derivative has H⁵ norm at most the gradient H⁵ sum
* `derivative_memLp_five`: if all derivatives of order at most six are in L², then every first
  derivative has all derivatives of order at most five in L²
* `scalarCommutator_recurrence`: the commutator recurrence: for a word `w` of length `n+1`, the
  commutator is `D^{init w}((∂_last f) g)` plus the commutator of `init w` with `∂_last g`
* `mixed_scalarCommutator_bound`: for words `w`, `v` with `n + l ≤ 6`, the commutator of `w` applied
  to `D^v g` is in L² with norm at most `(2ⁿ − 1)·mixedConstant·gradientFiveNorm f·‖g‖_{H⁵}`
* `scalarCommutator_bound`: for a word of length `n ≤ 6`, the scalar commutator is in L² with norm
  at most `(2ⁿ − 1)·mixedConstant·gradientFiveNorm f·‖g‖_{H⁵}`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.BaseTransportCommutator

open MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives
  Euler.CylinderSobolev Euler.H6Nonlinear Euler.MixedH5Product
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sum `∑ᵢ ‖∂ᵢ f‖_{H⁵}` of the H⁵ norms of the four first derivatives. -/
@[expose] def gradientFiveNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : ℝ :=
  ∑ i : Fin 4, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f)

/-- The gradient H⁵ sum is nonnegative. -/
theorem gradientFiveNorm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : 0 ≤ gradientFiveNorm period f :=
  Finset.sum_nonneg fun _ _ ↦ liftSobolevNorm_nonneg period 5 _

/-- Each first derivative has H⁵ norm at most the gradient H⁵ sum. -/
private theorem derivative_le_gradientFiveNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) (i : Fin 4) :
    liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤
      gradientFiveNorm period f :=
  Finset.single_le_sum
    (f := fun j : Fin 4 ↦ liftSobolevNorm period 5
        (fieldDerivative period (standardDirection j) f))
    (fun j _ ↦ liftSobolevNorm_nonneg period 5 (fieldDerivative period (standardDirection j) f))
        (Finset.mem_univ i)

/-- If all derivatives of order at most six are in L², then every first derivative has all
derivatives of order at most five in L². -/
private theorem derivative_memLp_five {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F)
    (hfL : ∀ j ≤ 6, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2
      (liftMeasure period))
    (i : Fin 4) : ∀ j ≤ 5, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f)) 2
      (liftMeasure period) := by
  intro j hj w
  exact word_memLp period (by omega : 1+j ≤ 6) w (fun _ : Fin 1 ↦ i) f hfL

/-- The commutator `D^w(f g) − f D^w g` of a derivative word with multiplication by a scalar. -/
@[expose] def scalarCommutator {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^3) : LiftDomain period → ℝ^3 :=
  iteratedFieldDerivative period w (fun x ↦ f x • g x) -
    (fun x ↦ f x • iteratedFieldDerivative period w g x)

omit [Fact (0 < period)] in
/-- The commutator recurrence: for a word `w` of length `n+1`, the commutator is
`D^{init w}((∂_last f) g)` plus the commutator of `init w` with `∂_last g`. -/
theorem scalarCommutator_recurrence {n : ℕ} (w : Fin (n + 1) → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    scalarCommutator period w f g =
      iteratedFieldDerivative period (Fin.init w)
        (fun x ↦ fieldDerivative period (standardDirection (w (Fin.last n))) f x • g x) +
      scalarCommutator period (Fin.init w) f
      (fieldDerivative period (standardDirection (w (Fin.last n))) g) := by
  unfold scalarCommutator
  rw [word_init_last period w, fieldDerivative_smul period _ f g hf hg]
  have hleft : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x ↦ fieldDerivative period (standardDirection (w (Fin.last n))) f x • g x) x) :=
    fun x ↦ (fieldDerivative_smooth period _ f hf x).smul (hg x)
  have hright : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x ↦ f x • fieldDerivative period (standardDirection (w (Fin.last n))) g x) x) :=
    fun x ↦ (hf x).smul (fieldDerivative_smooth period _ g hg x)
  rw [word_add period (Fin.init w) _ _ hleft hright, word_init_last period w g]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- For words `w`, `v` with `n + l ≤ 6`, the commutator of `w` applied to `D^v g` is in L² with
norm at most `(2ⁿ − 1)·mixedConstant·gradientFiveNorm f·‖g‖_{H⁵}`. -/
private theorem mixed_scalarCommutator_bound {n l : ℕ} (hnl : n + l ≤ 6)
    (w : Fin n → Fin 4) (v : Fin l → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2
      (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2
      (liftMeasure period)) :
    MemLp (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2
    (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2
      (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f *
        liftSobolevNorm period 5 g := by
  induction n generalizing l with
  | zero => simp [scalarCommutator, iteratedFieldDerivative_zero]
  | succ n ih =>
    let i := w (Fin.last n)
    have hgV := iteratedFieldDerivative_smooth period v g hg
    rw [scalarCommutator_recurrence period w f _ hf hgV]
    have h1 := mixed_outer_product_bound period (by omega : n+0+l ≤ 5) (Fin.init w) Fin.elim0 v
      (fieldDerivative period (standardDirection i) f) g (fieldDerivative_smooth period _ f hf) hg
      (derivative_memLp_five period f hfL i) hgL
    have h2 := ih (by omega : n+(l+1) ≤ 6) (Fin.init w) (Fin.cons i v)
    have h3 : (eLpNorm (iteratedFieldDerivative period (Fin.init w)
        (fun x ↦ fieldDerivative period (standardDirection i) f x •
            iteratedFieldDerivative period v g x))
        2 (liftMeasure period)).toReal ≤
            (2 : ℝ)^n * mixedConstant period * gradientFiveNorm period f *
                liftSobolevNorm period 5 g :=
      h1.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (derivative_le_gradientFiveNorm period f i)
          (mul_nonneg (pow_nonneg (by norm_num) n) (mixedConstant_nonneg period)))
        (liftSobolevNorm_nonneg period 5 g))
    refine ⟨h1.1.add h2.1, ?_⟩
    have hh := fieldL2_add_le period _ _ h1.1 h2.1
    exact hh.trans ((add_le_add h3 h2.2).trans_eq (by rw [pow_succ]; ring))

/-- For a word of length `n ≤ 6`, the scalar commutator is in L² with norm at most
`(2ⁿ − 1)·mixedConstant·gradientFiveNorm f·‖g‖_{H⁵}`. -/
theorem scalarCommutator_bound {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2
      (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2
      (liftMeasure period)) :
    MemLp (scalarCommutator period w f g) 2 (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f g) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f *
        liftSobolevNorm period 5 g := by
  exact mixed_scalarCommutator_bound period (by omega : n+0 ≤ 6) w Fin.elim0 f g hf hg hfL hgL

end Euler.BaseTransportCommutator
