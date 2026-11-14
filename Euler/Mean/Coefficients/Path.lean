/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Bounded.Coefficient.Smooth

/-!
# Translation of coefficient paths

The spatial regularity of the mean inverse comes from translating the coefficients in space,
uniformly along the time interval. The translated coefficient path and the directional derivative
path built from the spatial derivative satisfy a Taylor bound, and translation has a Fréchet
derivative in the uniform time-path norm.

## Main definitions

* `translateCoefficientPath`: the coefficient path translated in space.
* `pathDerivativeMap`: its directional derivative, as a bounded linear map in the direction.

## Main results

* `translateCoefficientPath_taylor`: first-order Taylor bound in the uniform path norm.
* `translateCoefficientPath_hasFDerivAt`: Fréchet derivative of translation in the uniform path
  norm.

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

open MeasureTheory InnerProductSpace Set Filter
open scoped ContDiff BoundedContinuousFunction Topology

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance

/-- The coefficient path translated in space by `a`, `t ↦ A(t)(· + a)`. -/
@[expose] def translateCoefficientPath (A : C(K, ℝ^3 →ᵇ V)) (a : ℝ^3) : C(K, ℝ^3 →ᵇ V) :=
  (BoundedContinuousFunction.compContinuousCLM V ℝ
    ⟨fun x : ℝ^3 ↦ x+a, continuous_id.add continuous_const⟩).compLeftContinuous ℝ K A

omit [CompactSpace K] in
/-- Evaluation of the translated coefficient path. -/
@[simp] theorem translateCoefficientPath_apply (A : C(K, ℝ^3 →ᵇ V)) (a : ℝ^3) (t : K) :
    translateCoefficientPath A a t = translated (A t) a := by rfl

/-- The directional derivative path `t ↦ DA(t)(·) a`. -/
def pathDirection (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) (a : ℝ^3) : C(K, ℝ^3 →ᵇ V) :=
  ⟨fun t ↦ fieldDerivativeMap (DA t) a,
    ((derivativeBundling (V := V)).continuous.comp DA.continuous).clm_apply continuous_const⟩

omit [CompactSpace K] in
/-- Evaluation of the directional derivative path. -/
@[simp] theorem pathDirection_apply (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)))
    (a : ℝ^3) (t : K) (x : ℝ^3) : pathDirection DA a t x = DA t x a := by rfl

/-- The directional derivative path is bounded by `‖DA‖ ‖a‖`. -/
private theorem pathDirection_norm_le (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) (a : ℝ^3) :
    ‖pathDirection DA a‖ ≤ ‖DA‖ * ‖a‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro t
  exact (fieldDirection_norm_le (DA t) a).trans
    (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm t) (norm_nonneg a))

/-- The directional derivative path as a linear map in the direction. -/
def pathDerivativeLinear (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) :
    ℝ^3 →ₗ[ℝ] C(K, ℝ^3 →ᵇ V) where
  toFun := pathDirection DA
  map_add' a b := by ext t x; exact (DA t x).map_add a b
  map_smul' c a := by ext t x; exact (DA t x).map_smul c a

/-- The directional derivative path as a bounded linear map in the direction. -/
def pathDerivativeMap (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) :
    ℝ^3 →L[ℝ] C(K, ℝ^3 →ᵇ V) where
  toLinearMap := pathDerivativeLinear DA
  cont := AddMonoidHomClass.continuous_of_bound (pathDerivativeLinear DA) ‖DA‖
    (pathDirection_norm_le DA)

/-- Evaluation of the bundled directional derivative path. -/
@[simp] theorem pathDerivativeMap_apply (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)))
    (a : ℝ^3) (t : K) (x : ℝ^3) : pathDerivativeMap DA a t x = DA t x a := by rfl

/-- The bundled directional derivative has norm at most `‖DA‖`. -/
private theorem pathDerivativeMap_norm_le (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) :
    ‖pathDerivativeMap DA‖ ≤ ‖DA‖ :=
  (pathDerivativeMap DA).opNorm_le_bound (norm_nonneg DA) (pathDirection_norm_le DA)

/-- The map sending a derivative path to its bundled directional derivative, as a linear map. -/
@[expose] def pathDerivativeBundlingLinear : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) →ₗ[ℝ]
    (ℝ^3 →L[ℝ] C(K, ℝ^3 →ᵇ V)) where
  toFun := pathDerivativeMap
  map_add' A B := by ext v t x; rfl
  map_smul' c A := by ext v t x; rfl

/-- The map sending a derivative path to its bundled directional derivative, as a bounded linear
map. -/
@[expose] def pathDerivativeBundling : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) →L[ℝ]
    (ℝ^3 →L[ℝ] C(K, ℝ^3 →ᵇ V)) where
  toLinearMap := pathDerivativeBundlingLinear
  cont := by
    exact AddMonoidHomClass.continuous_of_bound (pathDerivativeBundlingLinear (K := K) (V := V)) 1
      (fun (A : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) ↦ by
        change ‖pathDerivativeMap A‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using pathDerivativeMap_norm_le A)

/-- First-order Taylor bound for translation of a coefficient path, with remainder controlled by
the second derivative. -/
private theorem translateCoefficientPath_taylor (A : C(K, ℝ^3 →ᵇ V))
    (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)))
    (hA : ∀ t, ContDiff ℝ ∞ (A t : ℝ^3 → V))
    (hDA : ∀ t x, DA t x = fderiv ℝ (A t : ℝ^3 → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (A t : ℝ^3 → V)) x‖ ≤ M) (a b : ℝ^3) :
    ‖translateCoefficientPath A b - translateCoefficientPath A a -
      pathDerivativeMap (translateCoefficientPath DA a) (b-a)‖ ≤ M * ‖b-a‖^2 := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (sq_nonneg _))).2
  intro t
  exact translated_taylor_bound (A t) (DA t) (hA t) (hDA t) M (h₂ t) a b

/-- If each `A(t)` is smooth with derivative `DA(t)` and uniformly bounded second derivative, then
`a ↦ (t ↦ A(t)(· + a))` has Fréchet derivative `pathDerivativeMap (translateCoefficientPath DA a)`
in the uniform path norm. -/
theorem translateCoefficientPath_hasFDerivAt (A : C(K, ℝ^3 →ᵇ V))
    (DA : C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)))
    (hA : ∀ t, ContDiff ℝ ∞ (A t : ℝ^3 → V))
    (hDA : ∀ t x, DA t x = fderiv ℝ (A t : ℝ^3 → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (A t : ℝ^3 → V)) x‖ ≤ M) (a : ℝ^3) :
    HasFDerivAt (translateCoefficientPath A)
      (pathDerivativeMap (translateCoefficientPath DA a)) a := by
  apply hasFDerivAt_iff_isLittleO.mpr
  refine (Asymptotics.IsBigO.of_bound M ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub a (by norm_num : 1 < 2))
  exact Eventually.of_forall fun b ↦ by
    simpa only [norm_pow, norm_norm] using translateCoefficientPath_taylor A DA hA hDA M hM h₂ a b

end Paths

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance

/-- The translated coefficient path specialized to matrix fields on `[0, T]`. -/
abbrev translatedPath (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (a : ℝ^3) :
    C(Icc (0 : ℝ) T, Field) := translateCoefficientPath A a

/-- Evaluation of the translated matrix coefficient path. -/
@[simp] theorem translatedPath_apply (T : ℝ) (A : C(Icc (0 : ℝ) T, Field))
    (a : ℝ^3) (t : Icc (0 : ℝ) T) (x : ℝ^3) : translatedPath T A a t x = A t (x+a) := by rfl

end Euler.MeanCoefficients
