/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Translation.Gram.Basic

/-!
# Spatial covariance of the mean Gram inverse

These identities hold at a single time slice in solenoidal L². The frame, its adjoint, the Gram
operator and the Gram inverse all commute with translation, and the lower frame bound survives
translation. They identify the continuous acceleration family with the translate of the original
acceleration, including at the endpoint times.

## Main definitions

* `acceleration`: the one-time acceleration operator.

## Main results

* `gramInverse_translation`: the Gram inverse commutes with translation.
* `acceleration_translation`: the acceleration commutes with translation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPointwiseGramTranslation

open InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.TransverseGramInverse

/-- Two solenoidal fields with the same inner products against every translated field are equal. -/
private theorem eq_of_translated_inner (a : ℝ^3) (x y : solenoidalSpace)
    (h : ∀ v, ⟪x, solenoidalTranslation a v⟫_ℝ = ⟪y, solenoidalTranslation a v⟫_ℝ) : x = y := by
  apply ext_inner_right ℝ
  intro v
  simpa only [solenoidalTranslation_add, add_neg_cancel, solenoidalTranslation_zero] using
    h (solenoidalTranslation (-a) v)

/-- The translated frame applied to a translated field is the translate of the frame applied to
the field. -/
theorem frame_translation (a : ℝ^3) (F : L2 →L[ℝ] L2) (v : solenoidalSpace) :
    ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
      translation a ((F.comp solenoidalSpace.subtypeL) v) :=
  translateOperator_translation a F (v : L2)

/-- The adjoint of the translated frame commutes with translation. -/
private theorem frameAdjoint_translation (a : ℝ^3) (F : L2 →L[ℝ] L2) (f : L2) :
    ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint (translation a f) =
      solenoidalTranslation a ((F.comp solenoidalSpace.subtypeL).adjoint f) := by
  apply eq_of_translated_inner a
  intro v
  exact (adjoint_inner_left ((translateOperator a F).comp solenoidalSpace.subtypeL)
      (solenoidalTranslation a v) (translation a f)).trans
    ((congrArg (fun z : L2 ↦ ⟪translation a f,z⟫_ℝ) (frame_translation a F v)).trans
      (((translation a).inner_map_map f ((F.comp solenoidalSpace.subtypeL) v)).trans
        ((adjoint_inner_left (F.comp solenoidalSpace.subtypeL) v f).symm.trans
          ((solenoidalTranslation a).inner_map_map
              ((F.comp solenoidalSpace.subtypeL).adjoint f) v).symm)))

/-- The Gram operator of the translated frame commutes with translation. -/
private theorem gram_translation (a : ℝ^3) (F : L2 →L[ℝ] L2) (v : solenoidalSpace) :
    gram ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
      solenoidalTranslation a (gram (F.comp solenoidalSpace.subtypeL) v) :=
  (congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint
    (frame_translation a F v)).trans
      (frameAdjoint_translation a F ((F.comp solenoidalSpace.subtypeL) v))

/-- The translated frame satisfies the same lower bound as the original frame. -/
theorem translated_lower (a : ℝ^3) (F : L2 →L[ℝ] L2) (c : ℝ)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) :
    c*‖v‖^2 ≤ ‖((translateOperator a F).comp solenoidalSpace.subtypeL) v‖^2 := by
  have h := hF (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤ ‖F (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F (translation (-a) (v : L2)))‖^2
  simpa only [LinearIsometry.norm_map] using h

/-- The Gram inverse of the translated frame commutes with translation. -/
private theorem gramInverse_translation (a : ℝ^3) (F : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (g : solenoidalSpace) :
    gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL) c hc
        (translated_lower a F c hF) (solenoidalTranslation a g) =
      solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g) := by
  have he := (gram_translation a F (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)).trans
    (congrArg (solenoidalTranslation a)
        (gram_gramInverse_apply (F.comp solenoidalSpace.subtypeL) c hc hF g))
  have hi := congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
    c hc (translated_lower a F c hF)) he
  exact hi.symm.trans
      (gramInverse_gram_apply ((translateOperator a F).comp solenoidalSpace.subtypeL)
    c hc (translated_lower a F c hF)
    (solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)))

/-- The one-time acceleration operator from the strong mean equation. -/
@[expose] def acceleration (F F₁ : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) (f : L2) : solenoidalSpace :=
  gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF
    ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2)))

/-- Simultaneously translating all data gives the translated acceleration. -/
theorem acceleration_translation (a : ℝ^3) (F F₁ : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) (f : L2) :
    acceleration (translateOperator a F) (translateOperator a F₁) c hc
        (translated_lower a F c hF) (solenoidalTranslation a v) (translation a f) =
      solenoidalTranslation a (acceleration F F₁ c hc hF v f) := by
  have hr : translation a f-(2 : ℝ) • translateOperator a F₁ (solenoidalTranslation a v : L2) =
      translation a (f-(2 : ℝ) • F₁ (v : L2)) := by
    exact (congrArg (fun z : L2 ↦ translation a f-(2 : ℝ) • z)
      (translateOperator_translation a F₁ (v : L2))).trans
        (((translation a).map_sub f ((2 : ℝ) • F₁ (v : L2))).trans
          (congrArg (fun z : L2 ↦ translation a f-z) ((translation a).map_smul (2 : ℝ) _))).symm
  have hg := (congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint hr).trans
    (frameAdjoint_translation a F (f-(2 : ℝ) • F₁ (v : L2)))
  exact (congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
      c hc (translated_lower a F c hF)) hg).trans
    (gramInverse_translation a F c hc hF
        ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2))))

end Euler.MeanPointwiseGramTranslation
