/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Translation.Gram.Basic
public import Euler.Analysis.Time.Lp.Acceleration.Forcing
import Euler.Original.Mean.Fixed.CoefficientRegularity

/-!
# Spatial estimates for the mean acceleration

The coordinate acceleration of (3.24) is recovered through the coercive Gram inverse. By
covariance, its parameterized solve is the spatial translation of the original field, so
derivative bounds of the translation orbit are bounds on spatial derivatives. The Gevrey
estimate gains one factorial shift over the velocity and forcing, under an explicit polynomial
condition on the radius.

## Main results

* `meanAcceleration_orbit_eq`: the translated acceleration is the Gram solve with translated data.
* `meanAcceleration_translation_contDiff`: smoothness of the translation orbit of the acceleration.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanAccelerationGevrey

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.MeanVariationalInverse
  Euler.MeanGramTranslation Euler.TimeLp Euler.MeanFixedCoefficientRegularity
  Euler.TimeLpGramInverse Euler.TimeLpGramGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (v : TimeLp T solenoidalSpace) (f : TimeLp T L2)

/-- Translating the L² acceleration by `a` gives the Gram solve with translated coefficients and
data. -/
theorem meanAcceleration_orbit_eq :
    (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hLower v f)) =
    fun a : ℝ^3 ↦ gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
      (translatedFrame_lower T F c hLower a)
      (Euler.TimeLpAccelerationForcing.forcing T hT
        (fun b ↦ solenoidalFrame T (translatePath T b F))
        (fun b ↦ solenoidalFrame T (translatePath T b F₁))
        (fun b ↦ timeTranslation T b f) (fun b ↦ timeSolenoidalTranslation T b v) a) :=
  funext (fun a ↦ (meanAcceleration_translate T hT a F F₁ c hc hLower v f).symm)

/-- If the translation orbits of `F`, `F₁`, `v` and `f` are `C^n`, so is the translation orbit of
the L² acceleration. -/
theorem meanAcceleration_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a v))
    (hf : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦
      timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hLower v f)) := by
  let Q := fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F)
  let Q₁ := fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F₁)
  have hQ : ContDiff ℝ n Q := contDiff_solenoidalFrame T (fun a ↦ translatePath T a F) hF
  have hQ₁ : ContDiff ℝ n Q₁ := contDiff_solenoidalFrame T (fun a ↦ translatePath T a F₁) hF₁
  have hg := Euler.TimeLpAccelerationForcing.forcing_contDiff T hT Q Q₁
    (fun a ↦ timeTranslation T a f) (fun a ↦ timeSolenoidalTranslation T a v) hQ hQ₁ hf hv
  have hs := gramSolution_contDiff T hT Q c hc (translatedFrame_lower T F c hLower)
    (Euler.TimeLpAccelerationForcing.forcing T hT Q Q₁
      (fun a ↦ timeTranslation T a f) (fun a ↦ timeSolenoidalTranslation T a v)) hQ hg
  exact Eq.mpr (congrArg (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ ContDiff ℝ n g)
    (meanAcceleration_orbit_eq T hT F F₁ c hc hLower v f)) hs

end Euler.MeanAccelerationGevrey
