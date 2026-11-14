/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Algebra.Real

import Euler.Analysis.Cylinder.Algebra.Vector
public import Euler.Analysis.Cylinder.Algebra.General

/-!
# Real and scalar-vector multiplication on the cylinder at order q ≥ 5

The complex algebra estimate of `Euler.Analysis.Cylinder.Algebra.General` transfers to real
fields through the isometric complexification `complexField`, and then coordinatewise to products
`f • g` of a scalar field with a field valued in `ℝ^d`. The constant for the scalar-vector product
is `d · algebraConstant q`. These are the forms used for the coefficients and nonlinear terms of
the correction equation (3.51) of the paper.

## Main results

* `real_cylinder_Hq_algebra`: the real cylinder algebra estimate
  `‖f g‖_{H^q} ≤ algebraConstant q · ‖f‖_{H^q} ‖g‖_{H^q}` for `q ≥ 5`, obtained from the complex one
  by complexification
* `cylinder_Hq_scalar_vector_product`: scalar-vector multiplication is bounded in every H^q,
  `q ≥ 5`: `‖f • g‖_{H^q} ≤ d · algebraConstant q · ‖f‖_{H^q} ‖g‖_{H^q}` for `g` valued in `ℝ^d`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.GeneralCylinderAlgebra

open MeasureTheory Euler.CylinderSobolev Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.RealCylinder Euler.VectorCylinder
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The real cylinder algebra estimate `‖f g‖_{H^q} ≤ algebraConstant q · ‖f‖_{H^q} ‖g‖_{H^q}` for
`q ≥ 5`, obtained from the complex one by complexification. -/
private theorem real_cylinder_Hq_algebra {q : ℕ} (hq : 5 ≤ q) (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2
      (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2
      (liftMeasure period)) :
    liftSobolevNorm period q (f * g) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have h := cylinder_Hq_algebra period hq (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj w ↦ by
      rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w))
    (fun j hj w ↦ by
      rw [complexField_word period w g hg]; exact complexField_memLp period _ (hgL2 j hj w))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_sobolevNorm period q (f * g) (fun x ↦ (hf x).mul (hg x)),
    complexField_sobolevNorm period q f hf, complexField_sobolevNorm period q g hg] at h
  exact h

/-- Scalar-vector multiplication is bounded in every H^q, `q ≥ 5`:
`‖f • g‖_{H^q} ≤ d · algebraConstant q · ‖f‖_{H^q} ‖g‖_{H^q}` for `g` valued in `ℝ^d`. -/
theorem cylinder_Hq_scalar_vector_product {q : ℕ} (hq : 5 ≤ q) (d : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → ℝ^d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2
      (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2
      (liftMeasure period)) :
    liftSobolevNorm period q (fun x ↦ f x • g x) ≤
      ((d : ℝ) * algebraConstant period q) * liftSobolevNorm period q f *
        liftSobolevNorm period q g := by
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x ↦ f x • g x) x) :=
    fun x ↦ (hf x).smul (hg x)
  have hcomp (i : Fin d) : ∀ j ≤ q, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate d i ∘ g)) 2 (liftMeasure period) :=
    fun j hj v ↦ postcomp_word_memLp period hj _ g hg hgL2 v
  have hA := vector_sobolevNorm_le_sum_coordinates period d q (fun x ↦ f x • g x) hs
    (fun i j hj v ↦ by
      rw [coordinate_smul]
      exact real_product_word_memLp period hq hj v f (coordinate d i ∘ g) hf
        (postcomp_smooth period _ g hg) hfL2 (hcomp i))
  have hB (i : Fin d) : liftSobolevNorm period q (coordinate d i ∘ (fun x ↦ f x • g x)) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
    rw [coordinate_smul]
    have h := real_cylinder_Hq_algebra period hq f (coordinate d i ∘ g) hf
      (postcomp_smooth period _ g hg) hfL2 (hcomp i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period q _ (coordinate_norm_le d i) g hg hgL2)
      (mul_nonneg (algebraConstant_nonneg period q) (liftSobolevNorm_nonneg period q f)))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (by ring))

end Euler.GeneralCylinderAlgebra
