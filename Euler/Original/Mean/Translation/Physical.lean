/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Time.Lp.Coefficient.Map

public import Euler.Mean.Translation.Operator
public import Euler.Mean.Strong.Estimates
import Euler.Original.Mean.Fixed.CoefficientRegularity

/-!
# Spatial orbit regularity for the physical mean fields

Multiplication by the frame preserves the smoothness of translation orbits. For the physical
velocity `B = F z_t` and its time derivative `B_t = F_t z_t + F z_tt`, built by the strong mean
solve, the translation orbit is therefore smooth whenever the orbits of the frame paths and of the
coordinate fields are.

## Main results

* `velocityField_translation_contDiff`: smoothness of the orbit of `B`.
* `velocityDerivative_translation_contDiff`: smoothness of the orbit of `B_t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPhysicalTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.MeanVariationalInverse Euler.TimeLp
  Euler.MeanFixedCoefficientRegularity Euler.TimeLpCoefficientMap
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

/-- The spatial orbit of a frame product. -/
private theorem frameApply_orbit_eq (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : TimeLp T solenoidalSpace) :
    (fun a : ℝ^3 ↦ timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) =
      fun a : ℝ^3 ↦ timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a v) :=
  funext (fun a ↦ (frameMultiplier_translate T hT a F v).symm)

/-- Spatial regularity survives multiplication by the frame. -/
private theorem frameApply_translation_contDiff (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : TimeLp T solenoidalSpace) {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a v)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦
      timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) := by
  have hQ := contDiff_solenoidalFrame T (fun a : ℝ^3 ↦ translatePath T a F) hF
  have hp := (contDiff_timeMultiplier T hT
    (fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F)) hQ).clm_apply hv
  exact Eq.mpr (congrArg (fun g : ℝ^3 → TimeLp T L2 ↦ ContDiff ℝ n g)
    (frameApply_orbit_eq T hT F v)) hp

end Euler.MeanPhysicalTranslation

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.MeanPhysicalTranslation Euler.TimeLp
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The translation orbit of `B_t` is `F_t z_t + F z_tt`, translated termwise. -/
private theorem velocityDerivative_orbit_eq :
    (fun a : ℝ^3 ↦ timeTranslation T a s.velocityDerivative) =
      fun a : ℝ^3 ↦ timeTranslation T a
      (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) +
        timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) s.acceleration) :=
  funext (fun a ↦ (timeTranslation T a).map_add _ _)

/-- The physical velocity has the spatial regularity of the coordinate velocity. -/
theorem velocityField_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a s.velocityField) :=
  frameApply_translation_contDiff T hT F s.velocityLp hF hv

/-- The time derivative `B_t` has a smooth translation orbit when the coefficients, `z_t` and `z_tt`
do. -/
theorem velocityDerivative_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a s.velocityDerivative) :=
  Eq.mpr (congrArg (fun g : ℝ^3 → TimeLp T L2 ↦ ContDiff ℝ n g) s.velocityDerivative_orbit_eq)
    ((frameApply_translation_contDiff T hT F₁ s.velocityLp hF₁ hv).add
      (frameApply_translation_contDiff T hT F s.acceleration hF ha))

end Euler.MeanVariationalInverse.StrongMeanEvolution
