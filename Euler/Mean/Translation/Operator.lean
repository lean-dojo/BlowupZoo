/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Translation.Time.Basic
public import Euler.Mean.Reconstruction.DisplacementRegularity

/-!
# Translated coefficient operators for the mean equation

The translated operator is conjugation by spatial translation on L². Its Bochner multiplier and
the H¹ frame derivative are covariant under this conjugation, and so are the terminal primitive
and the initial trace.

## Main definitions

* `translateOperator`: conjugation of an operator by translation.
* `translatePath`: the same at every time of a path.

## Main results

* `frameMultiplier_translate`: covariance of the frame multiplier.
* `frameDerivative_translate`: covariance of the H¹ product derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanOperatorTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.MeanTimeTranslation Euler.MeanVariationalInverse
  Euler.TimeH1OperatorProduct

/-- Spatial conjugation of a bounded operator on ordinary L². -/
@[expose] def translateOperator (a : ℝ^3) (A : L2 →L[ℝ] L2) : L2 →L[ℝ] L2 :=
  (translation a).toContinuousLinearMap.comp
    (A.comp (translation (-a)).toContinuousLinearMap)

/-- Conjugation by translation, evaluated at `u`. -/
@[simp] theorem translateOperator_apply (a : ℝ^3) (A : L2 →L[ℝ] L2) (u : L2) :
    translateOperator a A u = translation a (A (translation (-a) u)) := by rfl

/-- The translated operator applied to a translated field is the translate of `A u`. -/
theorem translateOperator_translation (a : ℝ^3) (A : L2 →L[ℝ] L2) (u : L2) :
    translateOperator a A (translation a u) = translation a (A u) := by
  simp only [translateOperator_apply, translation_add, neg_add_cancel, translation_zero]

/-- Translate the spatial operator at every time in the coefficient path. -/
@[expose] def translatePath (T : ℝ) (a : ℝ^3) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  ⟨fun t ↦ translateOperator a (F t),
    continuous_const.clm_comp (F.continuous.clm_comp continuous_const)⟩

/-- A translated operator path is translated pointwise in time. -/
@[simp] theorem translatePath_apply (T : ℝ) (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (t : Icc (0 : ℝ) T) :
    translatePath T a F t = translateOperator a (F t) := by rfl

/-- Translation commutes with the time multiplier. -/
theorem timeMultiplier_translate (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T L2) :
    timeMultiplier T hT (translatePath T a F) (timeTranslation T a u) =
      timeTranslation T a (timeMultiplier T hT F u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (translatePath T a F) (timeTranslation T a u),
    timeTranslation_ae T a u, timeTranslation_ae T a (timeMultiplier T hT F u),
    timeMultiplier_ae T hT F u] with t ht hu hτ hF
  exact (ht.trans (congrArg (translateOperator a (F (projIcc 0 T hT t))) hu)).trans
    ((translateOperator_translation a (F (projIcc 0 T hT t)) (u t)).trans
      ((congrArg (translation a) hF).symm.trans hτ.symm))

/-- The solenoidal frame multiplier has the corresponding covariance. -/
theorem frameMultiplier_translate (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a u) =
      timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (solenoidalFrame T (translatePath T a F))
      (timeSolenoidalTranslation T a u), timeSolenoidalTranslation_ae T a u,
    timeTranslation_ae T a (timeMultiplier T hT (solenoidalFrame T F) u),
    timeMultiplier_ae T hT (solenoidalFrame T F) u] with t ht hu hτ hF
  have hu' := congrArg (fun z : solenoidalSpace ↦ (z : L2)) hu
  change (timeSolenoidalTranslation T a u t : L2) = translation a (u t : L2) at hu'
  exact (ht.trans (congrArg (translateOperator a (F (projIcc 0 T hT t))) hu')).trans
    ((translateOperator_translation a (F (projIcc 0 T hT t)) (u t : L2)).trans
      ((congrArg (translation a) hF).symm.trans hτ.symm))

/-- The H¹ product derivative commutes with translated coefficients. -/
theorem frameDerivative_translate (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    productDerivative T hT (solenoidalFrame T (translatePath T a F))
        (solenoidalFrame T (translatePath T a F₁)) (timeSolenoidalTranslation T a u) =
      timeTranslation T a
        (productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁) u) := by
  change timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁))
      (primitiveTimeLp T hT (timeSolenoidalTranslation T a u))+
    timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a u) = _
  have h₁ := (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁)))
    (timeSolenoidalTranslation_primitiveTimeLp T hT a u)).trans
    (frameMultiplier_translate T hT a F₁ (primitiveTimeLp T hT u))
  exact (congrArg₂ (fun x y : TimeLp T L2 ↦ x+y) h₁ (frameMultiplier_translate T hT a F u)).trans
    ((timeTranslation T a).map_add _ _).symm

end Euler.MeanOperatorTranslation
