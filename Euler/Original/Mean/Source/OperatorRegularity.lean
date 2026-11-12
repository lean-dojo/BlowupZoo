/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Bounded.Coefficient.Jets

import Euler.Mean.Coefficients.Spatial
public import Euler.Mean.Boundary.Translation
public import Euler.Mean.Coefficients.PathJets
import Euler.Mean.Boundary.Differentiation.Frechet
import Euler.Original.Mean.Fixed.CoefficientRegularity
public import Euler.Original.Mean.Translation.Gram.Inverse

/-!
# Spatial regularity of the translated mean operator

Conjugating the L² operators of §3.3 by spatial translation is the same as translating the matrix
fields and cutoffs inside them. The identity holds for multipliers, operator paths and the boundary
operator (3.20), and the translated source operator and its primitive are smooth in the translation
parameter. Passing this through the fixed inverse gives smooth dependence of the source solution on
translation.

## Main results

* `translateOperator_boundary`: translation conjugates the boundary operator (3.20).
* `translatedSourceOperator_contDiff`: the translated source operator is smooth in the translation.
* `sourceSolution_translation_contDiff`: the source solution has a smooth translation orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace Euler.MeanOperatorTranslation

open ContinuousLinearMap EulerMeanSolenoidal Euler.MeanCoefficients EulerMeanBoundary

/-- Conjugation of the multiplier is multiplication by the translated field. -/
theorem translateOperator_multiplier (a : ℝ^3) (A : Field) :
    translateOperator a (multiplier A) = multiplier (translated A a) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := multiplier_translation A a (translation (-a) u)
  change translateOperator a (multiplier A) u = _ at h
  simpa only [translation_add, add_neg_cancel, translation_zero] using h

/-- The uniformly continuous coefficient path translates by spatial conjugation. -/
theorem translatePath_operatorPath (T : ℝ)
    (A : C(Set.Icc (0 : ℝ) T, Field)) (a : ℝ^3) :
    translatePath T a (operatorPath T A) = operatorPath T (translatedPath T A a) := by
  apply ContinuousMap.ext
  intro t
  exact translateOperator_multiplier a (A t)

/-- Conjugation translates both cutoffs in the Newtonian boundary operator. -/
private theorem translateOperator_mixedBoundary (a : ℝ^3) (χ ψ : Cutoff) :
    translateOperator a (mixedBoundaryOperator χ ψ) =
      mixedBoundaryOperator (χ.translate a) (ψ.translate a) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := mixedBoundaryOperator_translation a χ ψ (translation (-a) u)
  change translateOperator a (mixedBoundaryOperator χ ψ) u = _ at h
  simpa only [translation_add, add_neg_cancel, translation_zero] using h

/-- Conjugating `boundaryOperator χ` by translation gives the boundary operator of the translated
cutoff. -/
theorem translateOperator_boundary (a : ℝ^3) (χ : Cutoff) :
    translateOperator a (boundaryOperator χ) = boundaryOperator (χ.translate a) :=
  translateOperator_mixedBoundary a χ χ

end Euler.MeanOperatorTranslation

end

end

section

/-!
## Spatial regularity of the source mean operator

The coefficient families are built from bounded smooth matrix fields and smooth
compact cutoffs. Their operator regularity passes through the fixed mean inverse.
-/

noncomputable section

namespace Euler.MeanSourceOperatorRegularity

open Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.MeanCoefficients
  EulerMeanBoundary Euler.MeanOperatorTranslation Euler.MeanTimeTranslation
  Euler.MeanFixedTranslation Euler.MeanFixedCoefficientRegularity Euler.MeanFixedSpaceInverse
  Euler.MeanTranslatedInverse Euler.TimeLp Euler.CoerciveProjection
open scoped ContDiff

-- Reuse the nested Hilbert-space instances before forming operator families.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (M0 : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)) (χ : Cutoff) (L : ℝ)

/-- The translated source mean operator is smooth in the translation parameter. -/
private theorem translatedSourceOperator_contDiff :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatedMeanOperator T hT a
      (operatorPath T F.field) (operatorPath T F₁.field) (operatorPath T H.field)
      (multiplier M0.field) (boundaryOperator χ) L) := by
  have hA : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ boundaryOperator (χ.translate a)) :=
    mixedBoundaryOperator_contDiff χ χ
  have h := contDiff_fixedMeanOperator T hT
    (fun a ↦ operatorPath T (translatedPath T F.field a))
    (fun a ↦ operatorPath T (translatedPath T F₁.field a))
    (fun a ↦ operatorPath T (translatedPath T H.field a))
    (fun a ↦ multiplier (translated M0.field a))
    (fun a ↦ boundaryOperator (χ.translate a)) L
    (operatorPathTranslation_contDiff T F) (operatorPathTranslation_contDiff T F₁)
    (operatorPathTranslation_contDiff T H) (multiplierTranslation_contDiff M0) hA
  simpa only [translatedMeanOperator, translatePath_operatorPath,
    translateOperator_multiplier, translateOperator_boundary] using h

/-- The translated primitive in the forcing term is a smooth operator family. -/
private theorem translatedSourcePrimitive_contDiff :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatedMeanPrimitive T hT a
      (operatorPath T F.field) (operatorPath T F₁.field)) := by
  have h := contDiff_fixedMeanPrimitive T hT
    (fun a ↦ operatorPath T (translatedPath T F.field a))
    (fun a ↦ operatorPath T (translatedPath T F₁.field a))
    (operatorPathTranslation_contDiff T F) (operatorPathTranslation_contDiff T F₁)
  simpa only [translatedMeanPrimitive, translatePath_operatorPath] using h

/-- The source solution has a smooth translation orbit when the forcing does. Coercivity comes from
the boundary estimate (3.23). -/
theorem sourceSolution_translation_contDiff (c : ℝ) (hc : 0 < c)
    (hcoercive : ∀ v, c * ‖v‖ ^ 2 ≤
      ⟪fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L v, v⟫_ℝ)
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L) c hc hcoercive
          (-(fixedMeanPrimitive T hT (operatorPath T F.field) (operatorPath T F₁.field)).adjoint
            f))) :=
  solution_translation_contDiff T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L c hc hcoercive f
    (translatedSourceOperator_contDiff T hT F F₁ H M0 χ L)
    (translatedSourcePrimitive_contDiff T hT F F₁) hf

end Euler.MeanSourceOperatorRegularity

end

end
