/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Coefficients.Spatial

/-!
# Smooth dependence of bounded coefficients on translation

A bounded smooth field `A` on `ℝ^3` with bounded derivatives of every order defines the map `a ↦
A(· + a)` into bounded continuous fields. This map is smooth in the uniform norm, and its derivative
is the translated spatial derivative of `A`. Induction on the order proves all-order regularity. The
result supplies parameter smoothness of the translated coefficients used in the inverses of §3.3 and
§3.4.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pointwise application of a bounded field of derivatives is bounded by the uniform norm of
the field. -/
private theorem fieldDerivativeMap_norm_le (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) :
    ‖fieldDerivativeMap DA‖ ≤ ‖DA‖ :=
  (fieldDerivativeMap DA).opNorm_le_bound (norm_nonneg DA) (fieldDirection_norm_le DA)

/-- The linear map sending a bounded field of derivatives `DA` to the map `v ↦ (x ↦ DA x v)`. -/
@[expose] def derivativeBundlingLinear : (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) →ₗ[ℝ]
    (ℝ^3 →L[ℝ] (ℝ^3 →ᵇ V)) where
  toFun := fieldDerivativeMap
  map_add' A B := by rfl
  map_smul' c A := by rfl

/-- Currying a bounded field of linear maps is itself a bounded linear operation. -/
@[expose] def derivativeBundling : (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) →L[ℝ]
    (ℝ^3 →L[ℝ] (ℝ^3 →ᵇ V)) where
  toLinearMap := derivativeBundlingLinear
  cont := AddMonoidHomClass.continuous_of_bound derivativeBundlingLinear 1 (fun A ↦ by
    change ‖fieldDerivativeMap A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using fieldDerivativeMap_norm_le A)

/-- Currying `A` with the bundled map gives `fieldDerivativeMap A`. -/
@[simp] theorem derivativeBundling_apply (A : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) :
    derivativeBundling A = fieldDerivativeMap A := by rfl

/-- A concrete smooth coefficient with globally bounded derivatives of every order. -/
structure BoundedSmoothField (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The field as a bounded continuous function. -/
  field : ℝ^3 →ᵇ V
  /-- The field is smooth. -/
  smooth : ContDiff ℝ ∞ (field : ℝ^3 → V)
  /-- Every derivative tensor is bounded. -/
  bounded : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (field : ℝ^3 → V) x‖ ≤ C

namespace BoundedSmoothField

/-- The spatial derivative of a bounded smooth field, again a bounded smooth field. -/
def derivative (A : BoundedSmoothField V) : BoundedSmoothField (ℝ^3 →L[ℝ] V) where
  field := boundedDerivative A.field A.smooth (Classical.choose (A.bounded 1)) (fun x ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact Classical.choose_spec (A.bounded 1) x)
  smooth := A.smooth.fderiv_right (m := ∞) (by simp)
  bounded n := by
    change ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fderiv ℝ (A.field : ℝ^3 → V)) x‖ ≤ C
    simpa only [norm_iteratedFDeriv_fderiv] using A.bounded (n + 1)

/-- The derivative field at `x` is the Fréchet derivative of `A` at `x`. -/
@[simp] theorem derivative_field_apply (A : BoundedSmoothField V) (x : ℝ^3) :
    A.derivative.field x = fderiv ℝ (A.field : ℝ^3 → V) x := by rfl

/-- The derivative of `a ↦ A(· + a)` is the translated spatial derivative of `A`. -/
theorem translation_hasFDerivAt (A : BoundedSmoothField V) (a : ℝ^3) :
    HasFDerivAt (translated A.field) (fieldDerivativeMap (translated A.derivative.field a)) a := by
  obtain ⟨M, hM⟩ := A.bounded 2
  apply translated_hasFDerivAt A.field A.derivative.field A.smooth (fun _ ↦ rfl) M
  intro x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hM x

/-- The derivative of the translation map, as a function of `a`. -/
theorem translation_fderiv (A : BoundedSmoothField V) :
    fderiv ℝ (translated A.field) = fun a ↦ derivativeBundling (translated A.derivative.field a) :=
  funext (fun a ↦ (A.translation_hasFDerivAt a).fderiv)

/-- Finite-order smoothness of the translation map, by induction on the order. -/
private theorem contDiff_translated_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : BoundedSmoothField V),
      ContDiff ℝ n (translated A.field) := by
  induction n with
  | zero =>
    intro V _ _ A
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr (fun a ↦ (A.translation_hasFDerivAt a).continuousAt)
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (derivativeBundling (V := V)).contDiff.comp (ih (ℝ^3 →L[ℝ] V) A.derivative)

/-- Every spatial translation of a globally bounded smooth coefficient depends smoothly on its
parameter. -/
theorem translation_contDiff (A : BoundedSmoothField V) : ContDiff ℝ ∞ (translated A.field) :=
  contDiff_infty.mpr (fun n ↦ contDiff_translated_nat n V A)

end BoundedSmoothField

end Euler.MeanCoefficients
