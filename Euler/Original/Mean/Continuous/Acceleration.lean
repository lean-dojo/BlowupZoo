/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Basic
import Euler.Original.Mean.Translation.Gram.PointwiseGram
public import Euler.Original.Mean.Reconstruction.CoordinatePath
import Euler.Analysis.Continuous.Acceleration.Gevrey
public import Euler.Mean.Translation.Time.Continuous
import Euler.Original.Mean.Fixed.CoefficientRegularity

/-!
# Spatial orbits of the continuous mean acceleration

The coordinate acceleration `z_tt` of (3.24) is obtained at each time by the solenoidal Gram
inverse applied to `Pσ(Fᵀf - 2FᵀF_t z_t)`. The Gram inverse commutes with simultaneous
translation of its data. Hence the spatial orbit of the continuous acceleration path is the
solve with translated data, at every time including the endpoints, and it is as smooth as the
coefficient and data orbits.

## Main definitions

* `meanAccelerationPath`: the continuous coordinate acceleration.

## Main results

* `meanAccelerationPath_orbit_eq`: its translation orbit is the solve with translated data.
* `meanAccelerationPath_translation_contDiff`: its translation orbit is as smooth as the data
  orbits.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanContinuousAcceleration

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanOperatorTranslation
  Euler.MeanVariationalInverse Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanGramTranslation Euler.MeanFixedCoefficientRegularity Euler.ContinuousGramAcceleration
  Euler.ContinuousAccelerationGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance

variable (T : ℝ) (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (v : C(Icc (0 : ℝ) T, solenoidalSpace)) (f : C(Icc (0 : ℝ) T, L2))

/-- The continuous coordinate acceleration `z_tt`: at each time, the solenoidal Gram inverse of
`F(t)` applied to the right side of (3.24) built from `f` and `v`. -/
@[expose] def meanAccelerationPath : C(Icc (0 : ℝ) T,solenoidalSpace) :=
  accelerationPath T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower v f

/-- Translating the acceleration path by `a` gives the acceleration path built from the translated
coefficients and data. -/
theorem meanAccelerationPath_orbit_eq :
    (fun a : ℝ^3 ↦ coordinatePathTranslation T a (meanAccelerationPath T F F₁ c hc hLower v f)) =
      fun a : ℝ^3 ↦ accelerationPath T (solenoidalFrame T (translatePath T a F))
        (solenoidalFrame T (translatePath T a F₁)) c hc (translatedFrame_lower T F c hLower a)
        (coordinatePathTranslation T a v) (pathTranslation T a f) := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact (Euler.MeanPointwiseGramTranslation.acceleration_translation a (F t) (F₁ t)
    c hc (hLower t) (v t) (f t)).symm

/-- If the translation orbits of `F`, `F₁`, `v` and `f` are `C^n`, so is the translation orbit of
the acceleration path. -/
theorem meanAccelerationPath_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ coordinatePathTranslation T a v))
    (hf : ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a f)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦
      coordinatePathTranslation T a (meanAccelerationPath T F F₁ c hc hLower v f)) := by
  have hs := acceleration_contDiff T
    (fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F))
    (fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F₁))
    c hc (translatedFrame_lower T F c hLower)
    (fun a : ℝ^3 ↦ coordinatePathTranslation T a v) (fun a : ℝ^3 ↦ pathTranslation T a f)
    (contDiff_solenoidalFrame T (fun a ↦ translatePath T a F) hF)
    (contDiff_solenoidalFrame T (fun a ↦ translatePath T a F₁) hF₁) hv hf
  exact Eq.mpr (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,solenoidalSpace) ↦ ContDiff ℝ n g)
    (meanAccelerationPath_orbit_eq T F F₁ c hc hLower v f)) hs

end Euler.MeanContinuousAcceleration
