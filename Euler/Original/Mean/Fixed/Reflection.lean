/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reflection.Time
public import Euler.Original.Mean.Fixed.SpaceInverse

/-!
# Reflection covariance of the mean inverse

The symmetry reduction of §3 needs the mean inverse to commute with the spatial reflection
whenever the coefficients do. Each piece of the form (3.21) is checked separately: the time
derivative, the terminal primitive, the initial trace and the nonlocal boundary term. Uniqueness
of the coercive inverse then transports the reflection to the solution, with no symmetry assumed
of the solution.

## Main definitions

* `ReflectionInvariant`: an operator on L² commuting with the reflection.

## Main results

* `fixedMeanForm_reflection`: the fixed mean form is invariant under reflection of both arguments.
* `fixedMeanOperator_reflection`: the fixed mean operator commutes with reflection.
* `coerciveSolution_reflection`: the mean solution of the reflected forcing is the reflected
  solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

section

noncomputable section

namespace Euler.MeanFixedReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.MeanTimeReflection Euler.MeanVariationalInverse
  Euler.MeanFixedSpaceInverse Euler.CoerciveProjection

private local instance : NormedAddCommGroup L2 := inferInstance
private local instance : InnerProductSpace ℝ L2 := inferInstance
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- A spatial operator commutes with the reflection of L². -/
@[expose] def ReflectionInvariant (A : L2 →L[ℝ] L2) : Prop :=
  ∀ u, A (reflection u) = reflection (A u)

/-- A time multiplier by reflection-invariant operators commutes with reflection. -/
private theorem timeMultiplier_reflection (T : ℝ) (hT : 0 ≤ T)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (hF : ∀ t, ReflectionInvariant (F t))
    (u : TimeLp T L2) :
    timeMultiplier T hT F (timeReflection T u) = timeReflection T (timeMultiplier T hT F u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT F (timeReflection T u), timeReflection_ae T u,
    timeReflection_ae T (timeMultiplier T hT F u), timeMultiplier_ae T hT F u]
    with t h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg (F (projIcc 0 T hT t)) h₂)).trans
    ((hF (projIcc 0 T hT t) (u t)).trans ((congrArg reflection h₄).symm.trans h₃.symm))

/-- The solenoidal frame multiplier commutes with reflection when every frame operator does. -/
private theorem frameMultiplier_reflection (T : ℝ) (hT : 0 ≤ T)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (hF : ∀ t, ReflectionInvariant (F t))
    (u : TimeLp T solenoidalSpace) :
    timeMultiplier T hT (solenoidalFrame T F) (timeSolenoidalReflection T u) =
      timeReflection T (timeMultiplier T hT (solenoidalFrame T F) u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (solenoidalFrame T F) (timeSolenoidalReflection T u),
    timeSolenoidalReflection_ae T u,
    timeReflection_ae T (timeMultiplier T hT (solenoidalFrame T F) u),
    timeMultiplier_ae T hT (solenoidalFrame T F) u] with t h₁ h₂ h₃ h₄
  have h₂' := congrArg (fun z : solenoidalSpace ↦ (z : L2)) h₂
  change (timeSolenoidalReflection T u t : L2) = reflection (u t : L2) at h₂'
  exact (h₁.trans (congrArg (F (projIcc 0 T hT t)) h₂')).trans
    ((hF (projIcc 0 T hT t) (u t : L2)).trans ((congrArg reflection h₄).symm.trans h₃.symm))


end Euler.MeanFixedReflection

end

end

section

noncomputable section

namespace Euler.MeanFixedReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.MeanTimeReflection Euler.MeanVariationalInverse
  Euler.MeanFixedSpaceInverse Euler.CoerciveProjection

private local instance : NormedAddCommGroup L2 := inferInstance
private local instance : InnerProductSpace ℝ L2 := inferInstance
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
  (hF : ∀ t, ReflectionInvariant (F t)) (hF₁ : ∀ t, ReflectionInvariant (F₁ t))
  (hH : ∀ t, ReflectionInvariant (H t)) (hM0 : ReflectionInvariant M0) (hA : ReflectionInvariant A)

include hF hF₁ in
/-- The fixed physical derivative map commutes with reflection. -/
private theorem fixedMeanDerivative_reflection (u : TimeLp T solenoidalSpace) :
    fixedMeanDerivative T hT F F₁ (timeSolenoidalReflection T u) =
      timeReflection T (fixedMeanDerivative T hT F F₁ u) := by
  change timeMultiplier T hT (solenoidalFrame T F₁)
      (primitiveTimeLp T hT (timeSolenoidalReflection T u))+
    timeMultiplier T hT (solenoidalFrame T F) (timeSolenoidalReflection T u) = _
  have h₁ := (congrArg (timeMultiplier T hT (solenoidalFrame T F₁))
    (timeSolenoidalReflection_primitiveTimeLp T hT u)).trans
    (frameMultiplier_reflection T hT F₁ hF₁ (primitiveTimeLp T hT u))
  exact (congrArg₂ (fun x y : TimeLp T L2 ↦ x+y) h₁
    (frameMultiplier_reflection T hT F hF u)).trans ((timeReflection T).map_add _ _).symm

include hF hF₁ in
/-- The fixed physical primitive map commutes with reflection. -/
private theorem fixedMeanPrimitive_reflection (u : TimeLp T solenoidalSpace) :
    fixedMeanPrimitive T hT F F₁ (timeSolenoidalReflection T u) =
      timeReflection T (fixedMeanPrimitive T hT F F₁ u) :=
  (congrArg (primitiveTimeLp T hT) (fixedMeanDerivative_reflection T hT F F₁ hF hF₁ u)).trans
    (timeReflection_primitiveTimeLp T hT (fixedMeanDerivative T hT F F₁ u))

include hF hF₁ in
/-- The fixed initial trace commutes with reflection. -/
private theorem fixedMeanTrace_reflection (u : TimeLp T solenoidalSpace) :
    fixedMeanTrace T hT F F₁ (timeSolenoidalReflection T u) =
      reflection (fixedMeanTrace T hT F F₁ u) :=
  (congrArg (initialTrace T hT) (fixedMeanDerivative_reflection T hT F F₁ hF hF₁ u)).trans
    (timeReflection_initialTrace T hT (fixedMeanDerivative T hT F F₁ u))

include hM0 hA in
/-- The boundary coefficient `M₀ + L A` commutes with reflection. -/
private theorem boundaryCoefficient_reflection (u : L2) :
    (M0+L • A) (reflection u) = reflection ((M0+L • A) u) := by
  simp only [add_apply, smul_apply, hM0 u, hA u, map_add, map_smul]

include hF hF₁ hH hM0 hA in
/-- The full fixed mean form is invariant under simultaneous reflection of both arguments. -/
private theorem fixedMeanForm_reflection (u v : TimeLp T solenoidalSpace) :
    ⟪fixedMeanOperator T hT F F₁ H M0 A L (timeSolenoidalReflection T u),
      timeSolenoidalReflection T v⟫_ℝ = ⟪fixedMeanOperator T hT F F₁ H M0 A L u,v⟫_ℝ := by
  have hD (z) := fixedMeanDerivative_reflection T hT F F₁ hF hF₁ z
  have hJ (z) := fixedMeanPrimitive_reflection T hT F F₁ hF hF₁ z
  have hR (z) := fixedMeanTrace_reflection T hT F F₁ hF hF₁ z
  have hkin := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ) (hD u) (hD v)).trans
    ((timeReflection T).inner_map_map _ _)
  have hHJ := (congrArg (timeMultiplier T hT H) (hJ u)).trans
    (timeMultiplier_reflection T hT H hH (fixedMeanPrimitive T hT F F₁ u))
  have hpot := (congrArg₂ (fun x y : TimeLp T L2 ↦ ⟪x,y⟫_ℝ) hHJ (hJ v)).trans
    ((timeReflection T).inner_map_map _ _)
  have hCR := (congrArg (M0+L • A) (hR u)).trans
    (boundaryCoefficient_reflection M0 A L hM0 hA (fixedMeanTrace T hT F F₁ u))
  have hb := (congrArg₂ (fun x y : L2 ↦ ⟪x,y⟫_ℝ) hCR (hR v)).trans
    (reflection.inner_map_map _ _)
  exact (fixedMeanOperator_inner T hT F F₁ H M0 A L _ _).trans
    ((congrArg₂ (fun x y : ℝ ↦ x+y) (congrArg₂ (fun x y : ℝ ↦ x-y) hkin hpot) hb).trans
      (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).symm)

/-- Two vectors with equal pairings against every reflected vector are equal. -/
private theorem eq_of_reflected_pairing (x y : TimeLp T solenoidalSpace)
    (h : ∀ v, ⟪x, timeSolenoidalReflection T v⟫_ℝ = ⟪y, timeSolenoidalReflection T v⟫_ℝ) :
    x = y := by
  apply ext_inner_right ℝ
  intro v
  have hi := timeSolenoidalReflection_involutive T v
  exact (congrArg (fun z : TimeLp T solenoidalSpace ↦ ⟪x,z⟫_ℝ) hi).symm.trans
    ((h (timeSolenoidalReflection T v)).trans
      (congrArg (fun z : TimeLp T solenoidalSpace ↦ ⟪y,z⟫_ℝ) hi))

include hF hF₁ hH hM0 hA in
/-- The fixed mean operator commutes with reflection. -/
private theorem fixedMeanOperator_reflection (u : TimeLp T solenoidalSpace) :
    fixedMeanOperator T hT F F₁ H M0 A L (timeSolenoidalReflection T u) =
      timeSolenoidalReflection T (fixedMeanOperator T hT F F₁ H M0 A L u) := by
  apply eq_of_reflected_pairing T
  intro v
  exact (fixedMeanForm_reflection T hT F F₁ H M0 A L hF hF₁ hH hM0 hA u v).trans
    ((timeSolenoidalReflection T).inner_map_map _ _).symm

include hF hF₁ in
/-- The adjoint of the fixed primitive, which pulls back the forcing, commutes with reflection. -/
private theorem fixedMeanPrimitive_adjoint_reflection (f : TimeLp T L2) :
    (fixedMeanPrimitive T hT F F₁).adjoint (timeReflection T f) =
      timeSolenoidalReflection T ((fixedMeanPrimitive T hT F F₁).adjoint f) := by
  apply eq_of_reflected_pairing T
  intro v
  exact (adjoint_inner_left (fixedMeanPrimitive T hT F F₁)
      (timeSolenoidalReflection T v) (timeReflection T f)).trans
    ((congrArg (fun z : TimeLp T L2 ↦ ⟪timeReflection T f,z⟫_ℝ)
      (fixedMeanPrimitive_reflection T hT F F₁ hF hF₁ v)).trans
      (((timeReflection T).inner_map_map f (fixedMeanPrimitive T hT F F₁ v)).trans
        ((adjoint_inner_left (fixedMeanPrimitive T hT F F₁) v f).symm.trans
          ((timeSolenoidalReflection T).inner_map_map
              ((fixedMeanPrimitive T hT F F₁).adjoint f) v).symm)))

include hF hF₁ hH hM0 hA in
/-- The fixed mean solution with reflected forcing is the reflection of the solution, by uniqueness
of the coercive inverse. -/
theorem coerciveSolution_reflection (c : ℝ) (hc : 0 < c)
    (hO : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ)
    (f : TimeLp T L2) :
    timeSolenoidalReflection T
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO
        (-(fixedMeanPrimitive T hT F F₁).adjoint f)) =
    coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO
      (-(fixedMeanPrimitive T hT F F₁).adjoint (timeReflection T f)) := by
  apply (coerciveEquiv (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO).injective
  simp only [coerciveEquiv_apply]
  change fixedMeanOperator T hT F F₁ H M0 A L (timeSolenoidalReflection T
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))) =
    fixedMeanOperator T hT F F₁ H M0 A L
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO
        (-(fixedMeanPrimitive T hT F F₁).adjoint (timeReflection T f)))
  exact (fixedMeanOperator_reflection T hT F F₁ H M0 A L hF hF₁ hH hM0 hA _).trans
    ((congrArg (timeSolenoidalReflection T)
      (operator_inverse_apply (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO _)).trans
      (((timeSolenoidalReflection T).map_neg _).trans
        ((congrArg Neg.neg (fixedMeanPrimitive_adjoint_reflection T hT F F₁ hF hF₁ f).symm).trans
          (operator_inverse_apply (fixedMeanOperator T hT F F₁ H M0 A L) c hc hO _).symm)))

end Euler.MeanFixedReflection

end

end
