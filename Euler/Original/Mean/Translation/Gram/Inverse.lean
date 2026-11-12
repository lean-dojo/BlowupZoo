/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Fixed.Translation
import Euler.Analysis.Hilbert.Coercive.Parameter

/-!
# The mean inverse on translated coefficient families

This inverse is built from the translated fixed form with the original coercivity constant. Its
solution for translated forcing is the spatial translation of the original solution. Regularity
of the coefficient families in the translation parameter thus gives spatial regularity of the
solved field.

## Main definitions

* `translatedMeanInverse`: the inverse of the translated mean operator.
* `translatedMeanSolver`: the translated solver.

## Main results

* `translatedMeanSolver_covariance`: the translated solve is the orbit of the original solve.
* `solution_translation_contDiff`: smoothness of the solution orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanTranslatedInverse

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.MeanTimeTranslation Euler.MeanFixedSpaceInverse Euler.MeanFixedTranslation
  Euler.CoerciveProjection Euler.HilbertCoerciveParameter Euler.TransverseGramInverse
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the inverse and adjoint identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ)

/-- The inverse of the translated fixed mean operator. -/
@[expose]
def translatedMeanInverse (a : ℝ^3) : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  coerciveInverse (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)

/-- The translated forcing-to-coordinate-derivative solver. -/
@[expose] def translatedMeanSolver (a : ℝ^3) : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a).comp
    (-(translatedMeanPrimitive T hT a F F₁).adjoint)

/-- The coercive inverse commutes with simultaneous translation of all coefficients. -/
private theorem translatedMeanInverse_covariance (a : ℝ^3) (g : TimeLp T solenoidalSpace) :
    translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a (timeSolenoidalTranslation T a g) =
      timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g) := by
  apply (coerciveEquiv (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)).injective
  simp only [coerciveEquiv_apply]
  have hl := operator_inverse_apply (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)
        (timeSolenoidalTranslation T a g)
  have hr := (fixedMeanOperator_translate T hT a F F₁ H M0 A L
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g)).trans
    (congrArg (timeSolenoidalTranslation T a)
      (operator_inverse_apply (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g))
  exact hl.trans hr.symm

/-- The translated solve is the spatial orbit of the original solve. -/
theorem translatedMeanSolver_covariance (a : ℝ^3) (f : TimeLp T L2) :
    translatedMeanSolver T hT F F₁ H M0 A L c hc hcoercive a (timeTranslation T a f) =
      timeSolenoidalTranslation T a
        (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
          (-(fixedMeanPrimitive T hT F F₁).adjoint f)) := by
  have hforce := (congrArg (fun z : TimeLp T solenoidalSpace ↦ -z)
    (fixedMeanPrimitive_adjoint_translate T hT a F F₁ f)).trans
      ((timeSolenoidalTranslation T a).map_neg ((fixedMeanPrimitive T hT F F₁).adjoint f)).symm
  exact (congrArg (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a) hforce).trans
    (translatedMeanInverse_covariance T hT F F₁ H M0 A L c hc hcoercive a
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))

/-- Uniform coercivity gives a uniform inverse norm for the translated family. -/
theorem translatedMeanInverse_norm (a : ℝ^3) :
    ‖translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)

/-- Smooth translation orbits of the operator, the primitive and the forcing give a smooth
translation orbit of the solution. -/
theorem solution_translation_contDiff (f : TimeLp T L2) {n : ℕ∞ω}
    (hO : ContDiff ℝ n (fun a : ℝ^3 ↦ translatedMeanOperator T hT a F F₁ H M0 A L))
    (hJ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatedMeanPrimitive T hT a F F₁))
    (hf : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) := by
  have hAdj : ContDiff ℝ n (fun a : ℝ^3 ↦ (translatedMeanPrimitive T hT a F F₁).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ
  have hforce : ContDiff ℝ n (fun a : ℝ^3 ↦
      -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) :=
    (hAdj.clm_apply hf).neg
  have hsol := contDiff_coerciveSolution_variable
    (fun a : ℝ^3 ↦ translatedMeanOperator T hT a F F₁ H M0 A L) (fun _ ↦ c) (fun _ ↦ hc)
    (fun a ↦ translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)
    (fun a : ℝ^3 ↦ -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) hO
        hforce
  have heq :
      (fun a : ℝ^3 ↦ translatedMeanSolver T hT F F₁ H M0 A L c hc hcoercive a
          (timeTranslation T a f)) =
      (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
        (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
          (-(fixedMeanPrimitive T hT F F₁).adjoint f))) :=
    funext (fun a ↦ translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f)
  exact Eq.mp (congrArg (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ ContDiff ℝ n g) heq) hsol

end Euler.MeanTranslatedInverse
