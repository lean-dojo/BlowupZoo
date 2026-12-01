/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.Path.Calculus
import Euler.Original.Mean.Fixed.CoefficientRegularity
import Euler.Original.Mean.Translation.Gram.PointwiseGram

import Euler.Analysis.Gevrey.Basic
public import Euler.Original.Mean.Continuous.Acceleration
public import Euler.Analysis.Continuous.Time.Integral

/-!
# Spatial calculus for the physical mean derivative

The physical derivative is `B_t = F z_tt + F_t z_t`, a sum of two frame products. Multiplication
by the frame commutes with spatial translation, so the spatial smoothness and Gevrey bounds of
`B_t` follow from those of the coefficients and of `z_t`, `z_tt`, uniformly in time.

## Main results

* `framePathApply_translation_contDiff`: frame products of smooth orbits have smooth orbits.
* `classicalPhysicalDerivative_eq_products`: `B_t = F_t z_t + F z_tt`.
* `classicalPhysicalDerivative_translation_contDiff`: `B_t` has a smooth translation orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanContinuousPhysical

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanOperatorTranslation
  Euler.MeanVariationalInverse Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanFixedCoefficientRegularity Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance

variable (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (v : C(Icc (0 : ℝ) T, solenoidalSpace))

/-- Translating the frame product `F v` by `a` gives the product of the translated frame and the
translated `v`. -/
theorem framePathApply_orbit_eq :
    (fun a : ℝ^3 ↦ pathTranslation T a (multiplier (solenoidalFrame T F) v)) =
      fun a : ℝ^3 ↦ multiplier (solenoidalFrame T (translatePath T a F))
        (coordinatePathTranslation T a v) := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact (Euler.MeanPointwiseGramTranslation.frame_translation a (F t) (v t)).symm

/-- The frame product `F v` has a smooth spatial translation orbit when `F` and `v` do. -/
theorem framePathApply_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ coordinatePathTranslation T a v)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a (multiplier (solenoidalFrame T F) v)) :=
  Eq.mpr (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,L2) ↦ ContDiff ℝ n g)
    (framePathApply_orbit_eq T F v))
    (contDiff_apply (fun a ↦ solenoidalFrame T (translatePath T a F))
      (fun a ↦ coordinatePathTranslation T a v)
      (contDiff_solenoidalFrame T (fun a ↦ translatePath T a F) hF) hv)

end Euler.MeanContinuousPhysical

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanOperatorTranslation
  Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath Euler.MeanContinuousPhysical
  Euler.MeanContinuousAcceleration Euler.ContinuousTimeIntegral Euler.TimeLp
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (fC : C(Icc (0 : ℝ) T, L2))

/-- The continuous physical derivative is the sum of frame products `F_t z_t + F z_tt`. -/
theorem classicalPhysicalDerivative_eq_products :
    s.classicalPhysicalDerivative c hc hLower fC =
      multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath +
      multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC) := by rfl

/-- The continuous coordinate acceleration has a smooth spatial orbit. -/
theorem classicalAcceleration_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath))
    (hf : ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a fC)) :
    ContDiff ℝ n
    (fun a : ℝ^3 ↦ coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)) :=
  meanAccelerationPath_translation_contDiff T F F₁ c hc hLower s.coordinateVelocityPath fC hF hF₁ hv
      hf

/-- If the translation orbits of `F`, `F₁`, `z_t` and the forcing are `C^n`, so is the translation
orbit of `B_t`. -/
theorem classicalPhysicalDerivative_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath))
    (hf : ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a fC)) :
    ContDiff ℝ n
    (fun a : ℝ^3 ↦ pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)) := by
  have he : (fun a : ℝ^3 ↦ pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)) =
      fun a : ℝ^3 ↦
        pathTranslation T a (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath) +
        pathTranslation T a
            (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)) := by
    funext a
    exact (congrArg (pathTranslation T a)
      (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
      ((pathTranslation T a).map_add _ _)
  exact Eq.mpr (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,L2) ↦ ContDiff ℝ n g) he)
    ((framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv).add
      (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF
        (s.classicalAcceleration_translation_contDiff c hc hLower fC hF hF₁ hv hf)))

end Euler.MeanVariationalInverse.StrongMeanEvolution
