/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Strong.Estimates
public import Euler.Original.Mean.Fixed.Translation
public import Euler.Analysis.Time.Lp.Gram.Inverse

/-!
# Identifying the strong mean velocity with the fixed derivative variable

The coordinate label of a strong mean solution is absolutely continuous, has its L² velocity as
derivative, and has zero terminal trace. Uniqueness of the terminal primitive therefore
identifies every strong realization with the same fixed-coordinate derivative field. Spatial
estimates for the fixed inverse then apply to the physical velocity.

## Main definitions

* `meanAcceleration`: the acceleration from velocity and forcing.

## Main results

* `StrongMeanEvolution.velocityLp_eq_meanBackward`: strong velocities are the canonical derivative.
* `gramSolver_translate`: the Gram inverse commutes with translation.
* `acceleration_eq_meanAcceleration`: strong accelerations are the Gram solve.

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

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open MeasureTheory Set ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive
  EulerMeanSolenoidal Euler.VolterraConvolution Euler.TimeH1OperatorProduct

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The strong label is exactly the terminal primitive of its L² velocity. -/
private theorem terminalPrimitive_velocityLp (t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT s.velocityLp t = s.label t := by
  have hd : ∀ᵐ r ∂timeMeasure T, HasDerivAt s.label (s.velocityLp r) r := by
    filter_upwards [s.label_derivative, s.velocity_ae] with r hdr hvr
    exact hdr.congr_deriv hvr.symm
  exact (eq_realPrimitive_of_ac_hasDerivAt_ae T hT s.velocityLp s.label
    s.label_ac hd s.terminal t t.property).symm

/-- Differentiating the reconstructed displacement gives the original
variational derivative field. -/
private theorem productDerivative_velocityLp
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁) s.velocityLp = u := by
  apply terminalPrimitive_injective T hT
  apply ContinuousMap.ext
  intro t
  have hp := terminalPrimitive_productDerivative T hT (solenoidalFrame T F)
    (solenoidalFrame T F₁) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) s.velocityLp t
  have hlabel := (congrArg (F t) (s.label_eq t)).trans (hRight t (realPrimitive T u t))
  exact hp.trans
      ((congrArg (solenoidalFrame T F t) (s.terminalPrimitive_velocityLp t)).trans hlabel)

end Euler.MeanVariationalInverse.StrongMeanEvolution

namespace Euler.MeanVariationalInverse

open MeasureTheory Set ContinuousLinearMap Euler.TimeLp EulerMeanSolenoidal
  Euler.VolterraConvolution

/-- The velocity of a strong solution equals the fixed-coordinate derivative produced by the mean
inverse. -/
theorem StrongMeanEvolution.velocityLp_eq_meanBackward
    (T : ℝ) (hT : 0 ≤ T) (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (A : L2 →L[ℝ] L2) (L : ℝ) (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (s : StrongMeanEvolution T hT FInv F F₁ A L (u : TimeLp T L2) f)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    s.velocityLp = meanBackward T hT FInv F F₁ hInv u := by
  have hforward : meanTestMap T hT FInv F F₁ hF hInv s.velocityLp = u :=
    Subtype.ext (s.productDerivative_velocityLp hF hRight)
  exact (meanBackward_forward T hT FInv F F₁ hInv hF s.velocityLp).symm.trans
    (congrArg (meanBackward T hT FInv F F₁ hInv) hforward)

end Euler.MeanVariationalInverse

end

end

section

/-!
## Translation covariance of the mean acceleration

The Gram inverse on the solenoidal time space is the coercive inverse. Its translated
family has the same lower bound, and applying it gives the spatial orbit of the
acceleration. The last step uses the strong equation (3.24) of the variational solution.
-/

noncomputable section

open EulerMeanSolenoidal Euler.TimeLp

-- Reuse the nested Hilbert-space instances throughout both namespaces.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (Euler.TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (Euler.TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (Euler.TimeLp T solenoidalSpace) :=
    inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (Euler.TimeLp T solenoidalSpace) :=
    inferInstance

namespace Euler.MeanGramTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.MeanFixedTranslation
  Euler.MeanVariationalInverse Euler.TimeLp Euler.VolterraConvolution Euler.TimeLpGramInverse
  Euler.CoerciveProjection Euler.TransverseGramInverse Euler.TransverseStrongEstimates

variable (T : ℝ) (hT : 0 ≤ T)

/-- The spatially translated frame retains its original lower bound. -/
theorem translatedFrame_lower (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (c : ℝ)
    (hF : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (a : ℝ^3) (t : Icc (0 : ℝ) T) (v : solenoidalSpace) :
    c*‖v‖^2 ≤ ‖solenoidalFrame T (translatePath T a F) t v‖^2 := by
  have h := hF t (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤
    ‖F t (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F t (translation (-a) (v : L2)))‖^2
  simpa only [LinearIsometry.norm_map] using h

/-- The adjoint frame multiplier transforms by ordinary spatial translation. -/
private theorem frameMultiplier_adjoint_translate (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (f : TimeLp T L2) :
    (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
        (timeTranslation T a f) =
      timeSolenoidalTranslation T a ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T (translatePath T a F)))
      (timeSolenoidalTranslation T a v) (timeTranslation T a f)).trans
    ((congrArg (fun z : TimeLp T L2 ↦ ⟪timeTranslation T a f,z⟫_ℝ)
        (frameMultiplier_translate T hT a F v)).trans
      (((timeTranslation T a).inner_map_map f (timeMultiplier T hT (solenoidalFrame T F) v)).trans
        ((adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T F)) v f).symm.trans
          ((timeSolenoidalTranslation T a).inner_map_map
            ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) v).symm)))

/-- Spatial translation conjugates the time Gram operator. -/
private theorem gramOperator_translate (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    gramOperator T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (gramOperator T hT (solenoidalFrame T F) u) :=
  (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
    (frameMultiplier_translate T hT a F u)).trans
      (frameMultiplier_adjoint_translate T hT a F (timeMultiplier T hT (solenoidalFrame T F) u))

/-- The coercive Gram inverse commutes with spatial translation. No regularity of the solution is
assumed. -/
private theorem gramSolver_translate (a : ℝ^3)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (c : ℝ) (hc : 0 < c)
    (hF : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (g : TimeLp T solenoidalSpace) :
    gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
        (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a g) =
      timeSolenoidalTranslation T a (gramSolver T hT (solenoidalFrame T F) c hc hF g) := by
  apply (coerciveEquiv (gramOperator T hT (solenoidalFrame T (translatePath T a F))) c hc
    (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
      (translatedFrame_lower T F c hF a))).injective
  simp only [coerciveEquiv_apply]
  have hl := operator_inverse_apply (gramOperator T hT (solenoidalFrame T (translatePath T a F)))
    c hc (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
      (translatedFrame_lower T F c hF a)) (timeSolenoidalTranslation T a g)
  have hr :=
    (gramOperator_translate T hT a F (gramSolver T hT (solenoidalFrame T F) c hc hF g)).trans
    (congrArg (timeSolenoidalTranslation T a)
      (operator_inverse_apply (gramOperator T hT (solenoidalFrame T F)) c hc
        (gramOperator_coercive T hT (solenoidalFrame T F) c hF) g))
  exact hl.trans hr.symm

/-- The fixed-coordinate acceleration recovered from velocity and forcing. -/
@[expose] def meanAcceleration (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hF : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2) : TimeLp T solenoidalSpace :=
  gramSolver T hT (solenoidalFrame T F) c hc hF
    ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
      (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))

/-- The translated acceleration is obtained by the translated coefficients. -/
theorem meanAcceleration_translate (a : ℝ^3)
    (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hF : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2) :
    meanAcceleration T hT (translatePath T a F) (translatePath T a F₁) c hc
        (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a v)
        (timeTranslation T a f) =
      timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hF v f) := by
  have hr := congrArg (fun z : TimeLp T L2 ↦ timeTranslation T a f-(2 : ℝ) • z)
    (frameMultiplier_translate T hT a F₁ v)
  have hr' : timeTranslation T a f-(2 : ℝ) •
      timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁))
        (timeSolenoidalTranslation T a v) =
      timeTranslation T a (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v) :=
    hr.trans (by simp only [map_sub, map_smul])
  have hg := (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
      hr').trans
    (frameMultiplier_adjoint_translate T hT a F
      (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))
  exact (congrArg (gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
      (translatedFrame_lower T F c hF a)) hg).trans
    (gramSolver_translate T hT a F c hc hF
      ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
        (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v)))

end Euler.MeanGramTranslation

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap Euler.TimeLp Euler.VolterraConvolution
  EulerMeanSolenoidal Euler.TransverseGramInverse Euler.TransverseStrongEstimates
  Euler.TimeLpGramInverse Euler.MeanGramTranslation

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The acceleration of a strong solution equals the coercive Gram solve used for the spatial
estimates. -/
theorem acceleration_eq_meanAcceleration (c : ℝ) (hc : 0 < c)
    (hF : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2) :
    s.acceleration = meanAcceleration T hT F F₁ c hc hF s.velocityLp f := by
  have heq : ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) := by
    filter_upwards [s.equation, s.velocity_ae] with t ht hv
    have hh := congrArg (fun v : solenoidalSpace ↦
      solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv
    exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
      (f t) (s.acceleration t) (s.velocityLp t) (ht.trans hh.symm)
  exact (Euler.TransverseStrongEstimates.acceleration_eq_inverse T (solenoidalFrame T F)
    (solenoidalFrame T F₁) c hc hF hT s.velocityLp s.acceleration f heq).trans
      (congrArg (fun G : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace ↦
        G ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
          (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp)))
        (gramSolver_eq_multiplier T hT (solenoidalFrame T F) c hc hF)).symm

end Euler.MeanVariationalInverse.StrongMeanEvolution

end

end
