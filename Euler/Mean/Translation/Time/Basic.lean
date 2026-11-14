/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.BoundedMap
public import Euler.Mean.Translation.Solenoidal

/-!
# Spatial translation on the mean time space

Translation preserves solenoidal L² and its Bochner time space. The action is isometric, and it
commutes with the terminal primitive and the initial trace.

## Main definitions

* `solenoidalTranslation`: translation on solenoidal L².
* `timeTranslation`: translation at every time slice.
* `timeSolenoidalTranslation`: the same on the solenoidal time space.

## Main results

* `timeTranslation_primitiveTimeLp`: translation commutes with the terminal primitive.
* `timeTranslation_initialTrace`: translation commutes with the initial trace.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanTimeTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.TimeLpBoundedMap

/-- Spatial translation restricted to the ordinary solenoidal space. -/
@[expose] def solenoidalTranslation (a : ℝ^3) : solenoidalSpace →ₗᵢ[ℝ] solenoidalSpace where
  toLinearMap := ((translation a).toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (fun u ↦ translation_solenoidal_mem a u.property)
  norm_map' := fun u ↦ (translation a).norm_map (u : L2)

/-- Translation of a solenoidal field, seen in L². -/
@[simp] theorem solenoidalTranslation_coe (a : ℝ^3) (u : solenoidalSpace) :
    (solenoidalTranslation a u : L2) = translation a (u : L2) := by rfl

/-- Solenoidal translations compose additively. -/
theorem solenoidalTranslation_add (a b : ℝ^3) (u : solenoidalSpace) :
    solenoidalTranslation a (solenoidalTranslation b u) = solenoidalTranslation (a+b) u :=
  Subtype.ext (translation_add a b (u : L2))

/-- Solenoidal translation by zero is the identity. -/
@[simp] theorem solenoidalTranslation_zero (u : solenoidalSpace) :
    solenoidalTranslation 0 u = u := Subtype.ext (translation_zero (u : L2))

/-- Spatial translation at every Bochner time slice. -/
@[expose] def timeTranslation (T : ℝ) (a : ℝ^3) : TimeLp T L2 →ₗᵢ[ℝ] TimeLp T L2 :=
  timeLiftIsometry T (translation a)

/-- Spatial translation on the fixed solenoidal time Hilbert space. -/
@[expose] def timeSolenoidalTranslation (T : ℝ) (a : ℝ^3) :
    TimeLp T solenoidalSpace →ₗᵢ[ℝ] TimeLp T solenoidalSpace :=
  timeLiftIsometry T (solenoidalTranslation a)

/-- Time-space translation acts almost everywhere in time by pointwise translation. -/
theorem timeTranslation_ae (T : ℝ) (a : ℝ^3) (u : TimeLp T L2) :
    timeTranslation T a u =ᵐ[timeMeasure T] fun t ↦ translation a (u t) :=
  timeLift_ae T (translation a).toContinuousLinearMap u

/-- Solenoidal time-space translation acts almost everywhere in time by pointwise translation. -/
theorem timeSolenoidalTranslation_ae (T : ℝ) (a : ℝ^3) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a u =ᵐ[timeMeasure T] fun t ↦ solenoidalTranslation a (u t) :=
  timeLift_ae T (solenoidalTranslation a).toContinuousLinearMap u

/-- Solenoidal time-space translations compose additively. -/
theorem timeSolenoidalTranslation_add (T : ℝ) (a b : ℝ^3) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a (timeSolenoidalTranslation T b u) =
      timeSolenoidalTranslation T (a+b) u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalTranslation_ae T a (timeSolenoidalTranslation T b u),
    timeSolenoidalTranslation_ae T b u, timeSolenoidalTranslation_ae T (a+b) u] with t ha hb hab
  exact (ha.trans (congrArg (solenoidalTranslation a) hb)).trans
    ((solenoidalTranslation_add a b (u t)).trans hab.symm)

/-- Solenoidal time-space translation by zero is the identity. -/
@[simp] theorem timeSolenoidalTranslation_zero (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T 0 u = u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalTranslation_ae T 0 u] with t ht
  exact ht.trans (solenoidalTranslation_zero (u t))

/-- Translation commutes with the initial trace. -/
theorem timeTranslation_initialTrace (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3) (u : TimeLp T L2) :
    initialTrace T hT (timeTranslation T a u) = translation a (initialTrace T hT u) :=
  initialTrace_timeLift T hT (translation a).toContinuousLinearMap u

/-- Translation commutes with the terminal time primitive. -/
theorem timeTranslation_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3) (u : TimeLp T L2) :
    primitiveTimeLp T hT (timeTranslation T a u) = timeTranslation T a (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT (translation a).toContinuousLinearMap u

/-- Solenoidal translation commutes with the terminal time primitive. -/
theorem timeSolenoidalTranslation_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (u : TimeLp T solenoidalSpace) :
    primitiveTimeLp T hT (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap u

end Euler.MeanTimeTranslation
