/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reflection.Solenoidal
public import Euler.Mean.Translation.Time.Basic

/-!
# Reflection on mean time spaces

Spatial reflection acts pointwise in time on `TimeLp T L2` and `TimeLp T L²σ` as a linear
isometry. It commutes with the initial trace and the terminal primitive, the two time operations
in the mean form (3.21).

## Main definitions

* `solenoidalReflection`: reflection on solenoidal fields.
* `timeReflection`: reflection at every time on `TimeLp T L2`.
* `timeSolenoidalReflection`: reflection at every time on `TimeLp T L²σ`.

## Main results

* `timeReflection_initialTrace`: reflection commutes with the initial trace.
* `timeReflection_primitiveTimeLp`: reflection commutes with the terminal primitive.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanTimeReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.TimeLpBoundedMap

/-- Reflection restricted to the ordinary solenoidal subspace. -/
@[expose] def solenoidalReflection : solenoidalSpace →ₗᵢ[ℝ] solenoidalSpace where
  toLinearMap := (reflection.toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (fun u ↦ reflection_solenoidal_mem u.property)
  norm_map' := fun u ↦ reflection.norm_map (u : L2)

/-- Reflection on solenoidal fields is reflection of the underlying field. -/
@[simp] theorem solenoidalReflection_coe (u : solenoidalSpace) :
    (solenoidalReflection u : L2) = reflection (u : L2) := by rfl

/-- Reflection on solenoidal fields is an involution. -/
@[simp] private theorem solenoidalReflection_involutive (u : solenoidalSpace) :
    solenoidalReflection (solenoidalReflection u) = u :=
  Subtype.ext (reflection_involutive (u : L2))

/-- Spatial reflection applied at every time, on `TimeLp T L2`. -/
@[expose] def timeReflection (T : ℝ) : TimeLp T L2 →ₗᵢ[ℝ] TimeLp T L2 :=
  timeLiftIsometry T reflection

/-- Spatial reflection applied at every time, on `TimeLp T L²σ`. -/
@[expose] def timeSolenoidalReflection (T : ℝ) :
    TimeLp T solenoidalSpace →ₗᵢ[ℝ] TimeLp T solenoidalSpace :=
  timeLiftIsometry T solenoidalReflection

/-- Time reflection acts almost everywhere in time by spatial reflection. -/
theorem timeReflection_ae (T : ℝ) (u : TimeLp T L2) :
    timeReflection T u =ᵐ[timeMeasure T] fun t ↦ reflection (u t) :=
  timeLift_ae T reflection.toContinuousLinearMap u

/-- Solenoidal time reflection acts almost everywhere in time by spatial reflection. -/
theorem timeSolenoidalReflection_ae (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T u =ᵐ[timeMeasure T] fun t ↦ solenoidalReflection (u t) :=
  timeLift_ae T solenoidalReflection.toContinuousLinearMap u

/-- Solenoidal time reflection is an involution. -/
@[simp] theorem timeSolenoidalReflection_involutive (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T (timeSolenoidalReflection T u) = u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalReflection_ae T (timeSolenoidalReflection T u),
    timeSolenoidalReflection_ae T u] with t h₁ h₂
  exact h₁.trans ((congrArg solenoidalReflection h₂).trans (solenoidalReflection_involutive (u t)))

/-- Reflection commutes with the initial trace. -/
theorem timeReflection_initialTrace (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    initialTrace T hT (timeReflection T u) = reflection (initialTrace T hT u) :=
  initialTrace_timeLift T hT reflection.toContinuousLinearMap u

/-- Reflection commutes with the terminal primitive. -/
theorem timeReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    primitiveTimeLp T hT (timeReflection T u) = timeReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT reflection.toContinuousLinearMap u

/-- Solenoidal reflection commutes with the terminal primitive. -/
theorem timeSolenoidalReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T)
    (u : TimeLp T solenoidalSpace) :
    primitiveTimeLp T hT (timeSolenoidalReflection T u) =
      timeSolenoidalReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT solenoidalReflection.toContinuousLinearMap u

end Euler.MeanTimeReflection
