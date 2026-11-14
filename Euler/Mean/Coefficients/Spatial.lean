/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Coefficients.Multipliers
public import Euler.Mean.Translation.Solenoidal
import Euler.Mean.Localization.Cutoff.Taylor

/-!
# Spatial translation of matrix coefficients

Spatial translation `A ↦ A(· + a)` of a bounded field is differentiable in `a` for the sup norm
once the field has bounded first and second derivatives. The translated field and the directional
derivative field satisfy a Taylor bound, and translating the coefficient intertwines the multiplier
with the L² translations.

## Main definitions

* `translated`: the translated field `x ↦ A(x + a)`.
* `fieldDirection`: the directional derivative field `x ↦ DA(x) a`.

## Main results

* `translated_taylor_bound`: first-order Taylor bound for translation in sup norm.
* `translated_hasFDerivAt`: Fréchet derivative of translation in sup norm.
* `multiplier_translation`: translating the coefficient conjugates the multiplier by the L²
  translations.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace EulerMeanSolenoidal Filter
open scoped ContDiff BoundedContinuousFunction Topology

section BoundedFields

variable {V : Type*} [NormedAddCommGroup V]

/-- The bounded field translated in space by `a`, `x ↦ A(x + a)`. -/
@[expose] def translated (A : ℝ^3 →ᵇ V) (a : ℝ^3) : ℝ^3 →ᵇ V :=
  A.compContinuous ⟨fun x ↦ x+a, continuous_id.add continuous_const⟩

/-- Evaluation of the translated field. -/
@[simp] private theorem translated_apply (A : ℝ^3 →ᵇ V) (a x : ℝ^3) :
    translated A a x = A (x+a) := rfl

/-- Translation by zero is the identity. -/
@[simp] theorem translated_zero (A : ℝ^3 →ᵇ V) : translated A 0 = A := by
  ext x
  exact congrArg A (add_zero x)

variable [NormedSpace ℝ V]

/-- The derivative of a smooth field with bounded derivative, as a bounded continuous field. -/
@[expose] def boundedDerivative (A : ℝ^3 →ᵇ V) (hA : ContDiff ℝ ∞ (A : ℝ^3 → V))
    (C : ℝ) (hC : ∀ x, ‖fderiv ℝ (A : ℝ^3 → V) x‖ ≤ C) :
    ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (A : ℝ^3 → V))
    (hA.fderiv_right (m := ∞) (by simp)).continuous C hC

/-- The directional derivative field `x ↦ DA(x) a`. -/
@[expose] def fieldDirection (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) (a : ℝ^3) : ℝ^3 →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ DA x a)
    (DA.continuous.clm_apply continuous_const) (‖DA‖ * ‖a‖)
    (fun x ↦ (DA x).le_opNorm a |>.trans
      (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm x) (norm_nonneg a)))

/-- Evaluation of the directional derivative field. -/
@[simp] theorem fieldDirection_apply (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) (a x : ℝ^3) :
    fieldDirection DA a x = DA x a := by rfl

/-- The directional derivative field is bounded by `‖DA‖ ‖a‖`. -/
theorem fieldDirection_norm_le (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) (a : ℝ^3) :
    ‖fieldDirection DA a‖ ≤ ‖DA‖ * ‖a‖ :=
  (BoundedContinuousFunction.norm_le (f := fieldDirection DA a)
    (mul_nonneg (norm_nonneg DA) (norm_nonneg a))).2
    (fun x ↦ (DA x).le_opNorm a |>.trans
      (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm x) (norm_nonneg a)))

/-- The directional derivative field as a linear map in the direction. -/
@[expose] def fieldDerivativeLinear (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) : ℝ^3 →ₗ[ℝ] (ℝ^3 →ᵇ V) where
  toFun := fieldDirection DA
  map_add' a b := by ext x; exact (DA x).map_add a b
  map_smul' c a := by ext x; exact (DA x).map_smul c a

/-- The directional derivative field as a bounded linear map in the direction. -/
@[expose] def fieldDerivativeMap (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) : ℝ^3 →L[ℝ] (ℝ^3 →ᵇ V) where
  toLinearMap := fieldDerivativeLinear DA
  cont := AddMonoidHomClass.continuous_of_bound (fieldDerivativeLinear DA) ‖DA‖
    (fieldDirection_norm_le DA)

/-- Evaluation of the bundled directional derivative field. -/
@[simp] theorem fieldDerivativeMap_apply (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) (a x : ℝ^3) :
    fieldDerivativeMap DA a x = DA x a := by rfl

/-- First-order Taylor bound for spatial translation in sup norm, with remainder controlled by
the second derivative. -/
theorem translated_taylor_bound (A : ℝ^3 →ᵇ V) (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))
    (hA : ContDiff ℝ ∞ (A : ℝ^3 → V))
    (hDA : ∀ x, DA x = fderiv ℝ (A : ℝ^3 → V) x)
    (M : ℝ)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (A : ℝ^3 → V)) x‖ ≤ M) (a b : ℝ^3) :
    ‖translated A b - translated A a - fieldDerivativeMap (translated DA a) (b-a)‖ ≤
      M * ‖b-a‖^2 := by
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ (A : ℝ^3 → V)) 0)).trans (h₂ 0)
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hM (sq_nonneg _))).2
  intro x
  change ‖A (x+b) - A (x+a) - DA (x+a) (b-a)‖ ≤ _
  rw [hDA]
  have h := EulerMeanBoundary.norm_linearization_remainder_le
    (A : ℝ^3 → V) hA M h₂ (x+a) (b-a)
  have he : x+a+(b-a) = x+b := by abel
  rwa [he] at h

/-- If `A` is smooth with derivative `DA` and bounded second derivative, then `a ↦ A(· + a)` has
Fréchet derivative `v ↦ DA(· + a) v` in the sup norm. -/
theorem translated_hasFDerivAt (A : ℝ^3 →ᵇ V) (DA : ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))
    (hA : ContDiff ℝ ∞ (A : ℝ^3 → V))
    (hDA : ∀ x, DA x = fderiv ℝ (A : ℝ^3 → V) x)
    (M : ℝ)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (A : ℝ^3 → V)) x‖ ≤ M) (a : ℝ^3) :
    HasFDerivAt (translated A) (fieldDerivativeMap (translated DA a)) a := by
  apply hasFDerivAt_iff_isLittleO.mpr
  refine (Asymptotics.IsBigO.of_bound M ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub a (by norm_num : 1 < 2))
  exact Eventually.of_forall fun b ↦ by
    simpa only [norm_pow, norm_norm] using translated_taylor_bound A DA hA hDA M h₂ a b

end BoundedFields

/-- Multiplication by a translated coefficient intertwines the ordinary L² translations. -/
theorem multiplier_translation (A : Field) (a : ℝ^3) (u : L2) :
    translation a (multiplier A u) = multiplier (translated A a) (translation a u) := by
  apply Lp.ext
  filter_upwards [translation_ae a (multiplier A u),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (multiplier_ae A u), multiplier_ae (translated A a) (translation a u),
    translation_ae a u] with x hl hm hr hu
  rw [hl, hm, hr, hu, translated_apply]

end Euler.MeanCoefficients
