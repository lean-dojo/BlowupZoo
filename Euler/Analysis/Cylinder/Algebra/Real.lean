/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Algebra.General

/-!
# Real fields and linear postcomposition on the cylinder

Word derivatives commute with postcomposition by a bounded linear map. Applied to the embedding ℝ →
ℂ this identifies the Sobolev norm of a real field with that of its complexification, so the complex
H³ ↪ L∞ embedding and the H⁶ algebra estimate hold for real fields with the same constants.

## Main definitions

* `complexField`: the complexification `x ↦ (f x : ℂ)` of a real scalar field, an isometry pointwise

## Main results

* `iteratedFieldDerivative_postcomp`: postcomposition by a bounded linear map commutes with every
  word derivative `∂_w`
* `complexField_smooth`: complexification preserves smoothness of the local lifts
* `complexField_word`: word derivatives commute with complexification: `∂_w (f : ℂ) = (∂_w f : ℂ)`
* `complexField_eLpNorm`: complexification preserves the L² seminorm
* `complexField_memLp`: complexification preserves membership in L²
* `complexField_sobolevNorm`: complexification preserves the cylinder Sobolev norm
  `liftSobolevNorm s`
* `real_cylinder_pointwise_le_H3`: the H³ ↪ L∞ embedding for real fields: `|f x| ≤ C_emb ‖f‖_{H³}`
* `real_cylinder_H6_algebra`: the real H⁶ algebra estimate
  `‖f g‖_{H⁶} ≤ 5461 · 128 · L · ‖f‖_{H⁶} ‖g‖_{H⁶}`, with
  `L = Euler.CylinderAlgebra.lowDerivativeConstant`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.RealCylinder

open MeasureTheory Euler.CylinderSobolev Euler.CylinderAlgebra
open Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives
open scoped ENNReal NNReal ContDiff

variable (period : ℝ)

section LinearMaps
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposition by a bounded linear map commutes with a directional field derivative. -/
private theorem fieldDerivative_postcomp (L : F →L[ℝ] G) (a : LiftTangent)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    fieldDerivative period a (L ∘ f) = L ∘ fieldDerivative period a f := by
  funext x
  have h := L.hasFDerivAt.comp 0 (((hf x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] G ↦ A a) h.fderiv

/-- Postcomposition by a bounded linear map commutes with every word derivative `∂_w`. -/
theorem iteratedFieldDerivative_postcomp {n : ℕ} (L : F →L[ℝ] G) (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (L ∘ f) = L ∘ iteratedFieldDerivative period w f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w), fieldDerivative_postcomp period L _ _
      (iteratedFieldDerivative_smooth period (Fin.tail w) f hf)]
    rfl

end LinearMaps

/-- The complexification `x ↦ (f x : ℂ)` of a real scalar field, an isometry pointwise. -/
@[expose] noncomputable def complexField (f : LiftDomain period → ℝ) : LiftDomain period → ℂ :=
  Complex.ofRealCLM ∘ f

/-- Complexification preserves smoothness of the local lifts. -/
theorem complexField_smooth (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (complexField period f) x) :=
  fun x ↦ Complex.ofRealCLM.contDiff.comp (hf x)

/-- Word derivatives commute with complexification: `∂_w (f : ℂ) = (∂_w f : ℂ)`. -/
theorem complexField_word {n : ℕ} (w : Fin n → Fin 4) (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (complexField period f) =
      complexField period (iteratedFieldDerivative period w f) :=
  iteratedFieldDerivative_postcomp period Complex.ofRealCLM w f hf

variable [Fact (0 < period)]

/-- Complexification preserves the L² seminorm. -/
private theorem complexField_eLpNorm (f : LiftDomain period → ℝ) :
    eLpNorm (complexField period f) 2 (liftMeasure period) = eLpNorm f 2 (liftMeasure period) := by
  by_cases hf : AEStronglyMeasurable f (liftMeasure period)
  · apply eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf) hf
    filter_upwards [] with x
    exact Complex.norm_real _
  · have hcomplex : ¬ AEStronglyMeasurable (complexField period f) (liftMeasure period) := by
      intro h
      apply hf
      simpa [complexField] using Complex.continuous_re.comp_aestronglyMeasurable h
    simp only [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hcomplex]

/-- Complexification preserves membership in L². -/
theorem complexField_memLp (f : LiftDomain period → ℝ) (hf : MemLp f 2 (liftMeasure period)) :
    MemLp (complexField period f) 2 (liftMeasure period) :=
  Complex.ofRealCLM.comp_memLp' hf

/-- Complexification preserves the cylinder Sobolev norm `liftSobolevNorm s`. -/
theorem complexField_sobolevNorm (s : ℕ) (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    liftSobolevNorm period s (complexField period f) = liftSobolevNorm period s f := by
  unfold liftSobolevNorm
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  rw [complexField_word period w f hf, complexField_eLpNorm]

/-- The H³ ↪ L∞ embedding for real fields: `|f x| ≤ C_emb ‖f‖_{H³}`. -/
theorem real_cylinder_pointwise_le_H3 (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
  have h := cylinder_pointwise_le_H3 period (complexField period f)
    (complexField_smooth period f hf)
    (fun j hj w ↦ by
      rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w)) x
  rw [complexField_sobolevNorm period 3 f hf] at h
  simpa only [complexField, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real] using h

/-- The real H⁶ algebra estimate `‖f g‖_{H⁶} ≤ 5461 · 128 · L · ‖f‖_{H⁶} ‖g‖_{H⁶}`, with
`L = Euler.CylinderAlgebra.lowDerivativeConstant`. -/
theorem real_cylinder_H6_algebra (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ 6, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ 6, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    liftSobolevNorm period 6 (f*g) ≤ (5461 * 128 * lowDerivativeConstant period) *
      liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have h := cylinder_H6_algebra period (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj w ↦ by
      rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w))
    (fun j hj w ↦ by
      rw [complexField_word period w g hg]; exact complexField_memLp period _ (hgL2 j hj w))
  have he : complexField period f * complexField period g = complexField period (f*g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_sobolevNorm period 6 (f*g) (fun x ↦ (hf x).mul (hg x)),
    complexField_sobolevNorm period 6 f hf, complexField_sobolevNorm period 6 g hg] at h
  exact h

end Euler.RealCylinder

end

end
