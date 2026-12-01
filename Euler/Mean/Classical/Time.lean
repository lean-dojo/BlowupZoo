/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Strong.Estimates
public import Euler.Analysis.Continuous.Gram.Acceleration
import Euler.Analysis.Time.H1.ContinuousDerivative

/-!
# Classical time derivatives for the mean inverse

Given a continuous representative of the forcing, the strong mean equation (3.24) produces a
continuous coordinate acceleration `z_tt` and a continuous physical time derivative `B_t` of `B
= F z_t`. The absolutely continuous velocity paths then have these derivatives at every time of
`[0, T]`, one-sided at the endpoints.

## Main definitions

* `coordinateVelocityPath`: the continuous coordinate velocity `z_t`.
* `classicalAcceleration`: the continuous coordinate acceleration `z_tt`.
* `classicalPhysicalDerivative`: the continuous physical derivative `B_t`.

## Main results

* `physical_hasDerivWithinAt`: `B` has derivative `B_t` at every time of `[0, T]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory InnerProductSpace ContinuousLinearMap Euler.TimeLp EulerMeanSolenoidal
  Euler.VolterraConvolution Euler.TransverseGramInverse Euler.TimeH1FieldProduct
  Euler.TimeH1ContinuousDerivative Euler.ContinuousGramAcceleration

-- Fix the Hilbert-space instances before forming continuous operator paths.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The coordinate velocity `z_t` as a continuous path on `[0, T]` with values in the solenoidal
fields. -/
@[expose] def coordinateVelocityPath : C(Icc (0 : ℝ) T, solenoidalSpace) :=
  ⟨fun t ↦ s.velocity t, by
    have hc : ContinuousOn s.velocity (Icc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT] using s.velocity_ac.continuousOn
    exact hc.domRestrict⟩

/-- Evaluation of the continuous coordinate velocity path. -/
@[simp] theorem coordinateVelocityPath_apply (t : Icc (0 : ℝ) T) :
    s.coordinateVelocityPath t = s.velocity t := by rfl

/-- The continuous coordinate velocity path represents the L² coordinate velocity almost everywhere
in time. -/
private theorem coordinateVelocityPath_ae :
    (s.velocityLp : ℝ → solenoidalSpace) =ᵐ[timeMeasure T] extendPath T hT
      s.coordinateVelocityPath := by
  filter_upwards [s.velocity_ae, ae_restrict_mem measurableSet_Icc] with t hv ht
  change s.velocityLp t = s.velocity (projIcc 0 T hT t)
  rw [projIcc_of_mem hT ht]
  exact hv

/-- The projected equation (3.24) as a Gram equation: for almost every `t`, the solenoidal Gram
operator of `F(t)` applied to the acceleration is `F(t)ᵀ(f(t) - 2 F_t(t) z_t(t))`. -/
private theorem gram_equation_ae :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) := by
  filter_upwards [s.equation, s.velocity_ae] with t ht hv
  have hh := congrArg (fun v : solenoidalSpace ↦
    solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
      (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv
  exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
    (f t) (s.acceleration t) (s.velocityLp t) (ht.trans hh.symm)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (fC : C(Icc (0 : ℝ) T, L2))

/-- The continuous coordinate acceleration `z_tt`, obtained at each time by the solenoidal Gram
inverse from the continuous forcing `fC`. -/
@[expose] def classicalAcceleration : C(Icc (0 : ℝ) T, solenoidalSpace) :=
  accelerationPath T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower
    s.coordinateVelocityPath fC

/-- The continuous acceleration path represents the L² acceleration almost everywhere in time. -/
private theorem classicalAcceleration_ae
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (s.acceleration : ℝ → solenoidalSpace) =ᵐ[timeMeasure T]
      extendPath T hT (s.classicalAcceleration c hc hLower fC) :=
  accelerationPath_ae T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower hT
    s.velocityLp s.acceleration f s.coordinateVelocityPath fC s.coordinateVelocityPath_ae hf
        s.gram_equation_ae

/-- The continuous physical time derivative `B_t = F_t z_t + F z_tt`. -/
@[expose] def classicalPhysicalDerivative : C(Icc (0 : ℝ) T, L2) :=
  ⟨fun t ↦ F₁ t (s.coordinateVelocityPath t : L2) +
      F t (s.classicalAcceleration c hc hLower fC t : L2),
    (F₁.continuous.clm_apply
      (solenoidalSpace.subtypeL.continuous.comp s.coordinateVelocityPath.continuous)).add
      (F.continuous.clm_apply (solenoidalSpace.subtypeL.continuous.comp
        (s.classicalAcceleration c hc hLower fC).continuous))⟩

/-- The continuous path `classicalPhysicalDerivative` represents the L² time derivative
`velocityDerivative` of `B` almost everywhere in time. -/
private theorem classicalPhysicalDerivative_ae
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (s.velocityDerivative : ℝ → L2) =ᵐ[timeMeasure T]
      extendPath T hT (s.classicalPhysicalDerivative c hc hLower fC) := by
  filter_upwards [fieldProductDerivative_ae T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
      s.velocityLp s.acceleration, s.coordinateVelocityPath_ae,
    s.classicalAcceleration_ae c hc hLower fC hf] with t ht hv ha
  exact ht.trans (congrArg₂ (fun v a : solenoidalSpace ↦
    F₁ (projIcc 0 T hT t) (v : L2)+F (projIcc 0 T hT t) (a : L2)) hv ha)

/-- The physical velocity path has derivative `classicalPhysicalDerivative` within `[0, T]` at every
time of `[0, T]`. -/
theorem physical_hasDerivWithinAt
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt s.physicalPath (s.classicalPhysicalDerivative c hc hLower fC t)
      (Icc (0 : ℝ) T) t := by
  have hp := s.physicalPath_h1 hF
  exact hasDerivWithinAt_of_continuous_representative T hT s.velocityDerivative
    (s.classicalPhysicalDerivative c hc hLower fC)
        (s.classicalPhysicalDerivative_ae c hc hLower fC hf)
    s.physicalPath hp.1 hp.2.2 t

end Euler.MeanVariationalInverse.StrongMeanEvolution
