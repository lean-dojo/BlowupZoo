/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Translation.Operator
public import Euler.Mean.Fixed.SpaceInverse

/-!
# Translation covariance of the fixed mean form

The full fixed form, including its nonlocal initial boundary operator, transforms by spatial
translation when the coefficients are translated. Consequently the translated operators are
coercive with the same constant, and the forcing adjoint commutes with translation. This is what
makes the translated inverse the translation of the inverse.

## Main definitions

* `translatedMeanOperator`: the fixed mean operator with translated coefficients.

## Main results

* `fixedMeanOperator_translate`: translation covariance of the fixed mean operator.
* `translatedMeanOperator_coercive`: the translated operators are coercive with the same constant.
* `fixedMeanPrimitive_adjoint_translate`: translation covariance of the forcing adjoint.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanFixedTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.MeanTimeTranslation Euler.MeanOperatorTranslation
  Euler.MeanFixedSpaceInverse Euler.MeanVariationalInverse

-- Reuse the nested Hilbert-space instances in the translation and adjoint identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)

/-- The fixed mean operator with translated spatial coefficients. -/
@[expose] def translatedMeanOperator : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  fixedMeanOperator T hT (translatePath T a F) (translatePath T a F₁) (translatePath T a H)
    (translateOperator a M0) (translateOperator a A) L

/-- The physical primitive map with translated coefficients. -/
@[expose] def translatedMeanPrimitive : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  fixedMeanPrimitive T hT (translatePath T a F) (translatePath T a F₁)

/-- Covariance of the physical derivative. -/
private theorem fixedMeanDerivative_translate (u : TimeLp T solenoidalSpace) :
    fixedMeanDerivative T hT (translatePath T a F) (translatePath T a F₁)
      (timeSolenoidalTranslation T a u) = timeTranslation T a (fixedMeanDerivative T hT F F₁ u) :=
  frameDerivative_translate T hT a F F₁ u

/-- Covariance of the physical primitive. -/
private theorem fixedMeanPrimitive_translate (u : TimeLp T solenoidalSpace) :
    translatedMeanPrimitive T hT a F F₁ (timeSolenoidalTranslation T a u) =
      timeTranslation T a (fixedMeanPrimitive T hT F F₁ u) :=
  (congrArg (primitiveTimeLp T hT) (fixedMeanDerivative_translate T hT a F F₁ u)).trans
    (timeTranslation_primitiveTimeLp T hT a (fixedMeanDerivative T hT F F₁ u))

/-- The initial trace with translated coefficients, applied to the translated field, is the
translated trace. -/
private theorem fixedMeanTrace_translate (u : TimeLp T solenoidalSpace) :
    fixedMeanTrace T hT (translatePath T a F) (translatePath T a F₁)
      (timeSolenoidalTranslation T a u) = translation a (fixedMeanTrace T hT F F₁ u) :=
  (congrArg (initialTrace T hT) (fixedMeanDerivative_translate T hT a F F₁ u)).trans
    (timeTranslation_initialTrace T hT a (fixedMeanDerivative T hT F F₁ u))

/-- The boundary coefficient `M0 + L A` with translated operators, applied to the translated field,
is the translated output. -/
private theorem boundaryCoefficient_translate (u : L2) :
    (translateOperator a M0 + L • translateOperator a A) (translation a u) =
      translation a ((M0+L • A) u) := by
  simp only [add_apply, smul_apply, translateOperator_translation, map_add, map_smul]

/-- The whole physical bilinear form is invariant under simultaneous translation. -/
private theorem fixedMeanForm_translate (u v : TimeLp T solenoidalSpace) :
    ⟪translatedMeanOperator T hT a F F₁ H M0 A L (timeSolenoidalTranslation T a u),
      timeSolenoidalTranslation T a v⟫_ℝ = ⟪fixedMeanOperator T hT F F₁ H M0 A L u, v⟫_ℝ := by
  have hD (z) := fixedMeanDerivative_translate T hT a F F₁ z
  have hJ (z) := fixedMeanPrimitive_translate T hT a F F₁ z
  have hR (z) := fixedMeanTrace_translate T hT a F F₁ z
  have hkin := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ) (hD u) (hD v)).trans
    ((timeTranslation T a).inner_map_map (fixedMeanDerivative T hT F F₁ u)
        (fixedMeanDerivative T hT F F₁ v))
  have hHJ := (congrArg (timeMultiplier T hT (translatePath T a H)) (hJ u)).trans
    (timeMultiplier_translate T hT a H (fixedMeanPrimitive T hT F F₁ u))
  have hpot := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ) hHJ (hJ v)).trans
    ((timeTranslation T a).inner_map_map
      (timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u)) (fixedMeanPrimitive T hT F F₁ v))
  have hCR := (congrArg (translateOperator a M0+L • translateOperator a A) (hR u)).trans
    (boundaryCoefficient_translate a M0 A L (fixedMeanTrace T hT F F₁ u))
  have hboundary := (congrArg₂ (fun x y : L2 ↦ ⟪x,y⟫_ℝ) hCR (hR v)).trans
    ((translation a).inner_map_map ((M0+L • A) (fixedMeanTrace T hT F F₁ u))
        (fixedMeanTrace T hT F F₁ v))
  exact (fixedMeanOperator_inner T hT (translatePath T a F) (translatePath T a F₁)
      (translatePath T a H) (translateOperator a M0) (translateOperator a A) L
      (timeSolenoidalTranslation T a u) (timeSolenoidalTranslation T a v)).trans
    ((congrArg₂ (fun x y : ℝ ↦ x+y) (congrArg₂ (fun x y : ℝ ↦ x-y) hkin hpot) hboundary).trans
      (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).symm)

/-- Translating by `-a` after `a` is the identity on solenoidal time paths. -/
private theorem timeSolenoidalTranslation_neg_cancel (v : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a (timeSolenoidalTranslation T (-a) v) = v :=
  (timeSolenoidalTranslation_add T a (-a) v).trans
    ((congrArg (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b v) (add_neg_cancel a)).trans
      (timeSolenoidalTranslation_zero T v))

/-- Two vectors with equal pairings against every translated vector are equal. -/
theorem eq_of_translated_pairing (x y : TimeLp T solenoidalSpace)
    (h : ∀ v, ⟪x, timeSolenoidalTranslation T a v⟫_ℝ = ⟪y, timeSolenoidalTranslation T a v⟫_ℝ) :
    x = y := by
  apply ext_inner_right ℝ
  intro v
  have hv := timeSolenoidalTranslation_neg_cancel T a v
  exact (congrArg (fun w : TimeLp T solenoidalSpace ↦ ⟪x,w⟫_ℝ) hv).symm.trans
    ((h (timeSolenoidalTranslation T (-a) v)).trans
      (congrArg (fun w : TimeLp T solenoidalSpace ↦ ⟪y,w⟫_ℝ) hv))

/-- The fixed mean operator with translated coefficients, applied to the translated field, is the
translated output. -/
theorem fixedMeanOperator_translate (u : TimeLp T solenoidalSpace) :
    translatedMeanOperator T hT a F F₁ H M0 A L (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (fixedMeanOperator T hT F F₁ H M0 A L u) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (fixedMeanForm_translate T hT a F F₁ H M0 A L u v).trans
    ((timeSolenoidalTranslation T a).inner_map_map (fixedMeanOperator T hT F F₁ H M0 A L u) v).symm

/-- The momentum form is invariant under simultaneous translation. -/
private theorem meanMomentumForm_translate (u v : TimeLp T solenoidalSpace) :
    ⟪meanMomentumOperator T hT (translatePath T a F) (translatePath T a F₁)
        (translateOperator a A) L (timeSolenoidalTranslation T a u),
      timeSolenoidalTranslation T a v⟫_ℝ = ⟪meanMomentumOperator T hT F F₁ A L u, v⟫_ℝ := by
  have hD (z) := fixedMeanDerivative_translate T hT a F F₁ z
  have hJ (z) := fixedMeanPrimitive_translate T hT a F F₁ z
  have hR (z) := fixedMeanTrace_translate T hT a F F₁ z
  have h₀ := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ)
    (frameMultiplier_translate T hT a F u) (hD v)).trans
    ((timeTranslation T a).inner_map_map (timeMultiplier T hT (solenoidalFrame T F) u)
      (fixedMeanDerivative T hT F F₁ v))
  have h₁ := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ)
    (frameMultiplier_translate T hT a F₁ u) (hJ v)).trans
    ((timeTranslation T a).inner_map_map (timeMultiplier T hT (solenoidalFrame T F₁) u)
      (fixedMeanPrimitive T hT F F₁ v))
  have hA := (congrArg (translateOperator a A) (hR u)).trans
    (translateOperator_translation a A (fixedMeanTrace T hT F F₁ u))
  have h₂ := (congrArg₂ (fun x y : L2 ↦ ⟪x,y⟫_ℝ) hA (hR v)).trans
    ((translation a).inner_map_map (A (fixedMeanTrace T hT F F₁ u))
      (fixedMeanTrace T hT F F₁ v))
  exact (meanMomentumOperator_inner T hT (translatePath T a F) (translatePath T a F₁)
      (translateOperator a A) L (timeSolenoidalTranslation T a u)
      (timeSolenoidalTranslation T a v)).trans
    ((congrArg₂ (fun x y : ℝ ↦ x+y) (congrArg₂ (fun x y : ℝ ↦ x-y) h₀ h₁)
        (congrArg (fun x : ℝ ↦ L*x) h₂)).trans
      (meanMomentumOperator_inner T hT F F₁ A L u v).symm)

/-- If the mean form of the coefficients is the momentum form, then the mean form of the
translated coefficients is the momentum form of the translated `F`, `F₁` and `A`. The translated
`H` and `M0` do not enter. -/
theorem translatedMeanOperator_eq_momentum
    (hmom : fixedMeanOperator T hT F F₁ H M0 A L = meanMomentumOperator T hT F F₁ A L) :
    translatedMeanOperator T hT a F F₁ H M0 A L =
      meanMomentumOperator T hT (translatePath T a F) (translatePath T a F₁)
        (translateOperator a A) L := by
  apply ContinuousLinearMap.ext
  intro w
  apply eq_of_translated_pairing T a
  intro v
  have hw := timeSolenoidalTranslation_neg_cancel T a w
  have e₁ := congrArg (fun z : TimeLp T solenoidalSpace ↦
    ⟪translatedMeanOperator T hT a F F₁ H M0 A L z, timeSolenoidalTranslation T a v⟫_ℝ) hw
  have e₂ := congrArg (fun z : TimeLp T solenoidalSpace ↦
    ⟪meanMomentumOperator T hT (translatePath T a F) (translatePath T a F₁)
      (translateOperator a A) L z, timeSolenoidalTranslation T a v⟫_ℝ) hw
  have h₁ := fixedMeanForm_translate T hT a F F₁ H M0 A L
    (timeSolenoidalTranslation T (-a) w) v
  have h₂ := meanMomentumForm_translate T hT a F F₁ A L (timeSolenoidalTranslation T (-a) w) v
  have hm := congrArg (fun O : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace ↦
    ⟪O (timeSolenoidalTranslation T (-a) w), v⟫_ℝ) hmom
  exact e₁.symm.trans (h₁.trans (hm.trans (h₂.symm.trans e₂)))

/-- The fixed mean operator with translated coefficients is coercive with the same constant. -/
theorem translatedMeanOperator_coercive (c : ℝ)
    (hcoercive : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ)
    (v : TimeLp T solenoidalSpace) :
    c*‖v‖^2 ≤ ⟪translatedMeanOperator T hT a F F₁ H M0 A L v,v⟫_ℝ := by
  have h := hcoercive (timeSolenoidalTranslation T (-a) v)
  have heq := fixedMeanForm_translate T hT a F F₁ H M0 A L
    (timeSolenoidalTranslation T (-a) v) (timeSolenoidalTranslation T (-a) v)
  have hpair := congrArg (fun w : TimeLp T solenoidalSpace ↦
    ⟪translatedMeanOperator T hT a F F₁ H M0 A L w,w⟫_ℝ)
    (timeSolenoidalTranslation_neg_cancel T a v)
  have hnorm := congrArg (fun r : ℝ ↦ c*r^2) ((timeSolenoidalTranslation T (-a)).norm_map v)
  exact hnorm.symm.trans_le (h.trans_eq (heq.symm.trans hpair))

/-- The forcing adjoint with translated coefficients, applied to the translated forcing, is the
translated output. -/
theorem fixedMeanPrimitive_adjoint_translate (f : TimeLp T L2) :
    (translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f) =
      timeSolenoidalTranslation T a ((fixedMeanPrimitive T hT F F₁).adjoint f) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (adjoint_inner_left (translatedMeanPrimitive T hT a F F₁)
      (timeSolenoidalTranslation T a v) (timeTranslation T a f)).trans
    ((congrArg (fun z : TimeLp T L2 ↦ ⟪timeTranslation T a f,z⟫_ℝ)
        (fixedMeanPrimitive_translate T hT a F F₁ v)).trans
      (((timeTranslation T a).inner_map_map f (fixedMeanPrimitive T hT F F₁ v)).trans
        ((adjoint_inner_left (fixedMeanPrimitive T hT F F₁) v f).symm.trans
          ((timeSolenoidalTranslation T a).inner_map_map
              ((fixedMeanPrimitive T hT F F₁).adjoint f) v).symm)))

end Euler.MeanFixedTranslation
