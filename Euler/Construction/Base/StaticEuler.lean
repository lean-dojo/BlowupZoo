/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Geometry.Parity

import Euler.Construction.Base.Euler.Data.Parent
public import Euler.Construction.Parent.Packets.Fields.Parity
public import Euler.Construction.Static.Euler.Gevrey
import Euler.Construction.Static.Euler.Parity
public import Euler.Construction.Base.Euler.Data.LabelData
public import Euler.Construction.Parent.Evolution.State

/-!
# The base parent from the static Euler solution

The static Euler construction of `Euler.Construction.Static.Euler.Solution` gives, for an L² datum
`u` with jet bound `(C, R)` and zero divergence, a smooth Euler solution on `[0, ε]` with explicit
Gevrey bounds on its velocity and time derivative. On the shorter interval `[0, baseTime]` the flow
construction of `Euler.BaseParent` turns it into a parent with label data, inverse particle map and
Euler evolution. All constants and the horizon depend only on `P`, `C` and `R`, not on the datum
itself; `baseLabelConstant` is `labelCost` written out in terms of these constants. Oddness of the
velocity propagates to the parent by uniqueness of the particle flow. This is the local existence
step for the base solution `U_B` of §5.1 of the paper.

## Main definitions

* `Euler.Static.baseTime`: the base horizon: the flow horizon of the static solution, computed
  from the output velocity size and radius
* `Euler.Static.baseInclusion`: the inclusion `[0, baseTime] ⊆ [0, ε]`
* `Euler.Static.baseLabelConstant`: the label constant of the base parent, expressed through the
  output velocity size `B`, derivative size `C₁` and radius `S` of the static solution
* `Euler.Static.baseL2Data`: L² data for the base flow input, from the L² jet bounds of the
  static velocity and its time derivative
* `Euler.Static.baseParent`: the base parent at label scale `ell`
* `Euler.Static.baseLabelData`: label data of the base parent
* `Euler.Static.baseInverse`: the inverse particle map of the base parent
* `Euler.Static.baseEvolution`: the Euler evolution of the base parent: the static velocity,
  pressure and pressure force

## Main results

* `oddData_parent`: odd velocities give odd parent displacements by uniqueness of the particle flow
* `Euler.Static.baseInput_field`: the flow input velocity is the static local velocity
* `Euler.Static.baseParent_velocity_match`: the base parent velocity is the static velocity at
  the particle position
* `Euler.Static.baseParent_initial_velocity`: at time zero the base parent velocity is the datum
  `u`
* `Euler.Static.oddData_baseParent`: an odd datum gives an odd base parent

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseParent.Input

open Set EulerSmoothLimit Euler.SmoothBanachFlow Euler.ParentPacketFrames

variable (I : Input)

/-- Odd velocities give odd parent displacements by uniqueness of the particle flow. -/
private theorem oddData_parent (hodd : ∀ t, Function.Odd (I.field.field t : ℝ^3 → ℝ^3))
    (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) : OddData (I.parent ell hell hell1) := by
  change ∀ t, Function.Odd (I.displacement.field t : ℝ^3 → ℝ^3)
  intro t x
  rw [I.displacement_apply,I.displacement_apply,forward_odd I.T I.T_pos.le I.field hodd t]
  abel

end Euler.BaseParent.Input

namespace Euler.Static

open Set EulerSmoothLimit EulerLpTranslation Euler.ParentPacketFrames
  Euler.TimeIntervalRestriction Euler.ParameterWordGevrey Euler.SmoothFlowGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

/-- The base horizon: the flow horizon of the static solution, computed from the output velocity
size and radius. -/
@[expose] def baseTime (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : ℝ :=
  Euler.BaseParent.horizon (amplitude P C R hC hR)
    (outputVelocitySize P C R) (outputRadius R)

/-- The base horizon is positive. -/
theorem baseTime_pos (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 < baseTime P C R hC hR :=
  Euler.BaseParent.horizon_pos _ _ _ (amplitude_pos P C R hC hR)
    (outputVelocitySize_nonneg P C R hC hR) (outputRadius_pos R hR).le

/-- The base horizon is at most the existence time `ε` of the static solution. -/
theorem baseTime_le (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    baseTime P C R hC hR ≤ amplitude P C R hC hR :=
  Euler.BaseParent.horizon_le _ _ _

/-- The inclusion `[0, baseTime] ⊆ [0, ε]`. -/
@[expose] def baseInclusion (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) (baseTime P C R hC hR), Icc (0 : ℝ) (amplitude P C R hC hR)) :=
  initialInclusion _ _ (baseTime_le P C R hC hR)

/-- The label constant of the base parent, expressed through the output velocity size `B`,
derivative size `C₁` and radius `S` of the static solution. -/
@[expose] def baseLabelConstant (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : ℝ :=
  let T := baseTime P C R hC hR
  let B := outputVelocitySize P C R
  let S := outputRadius R
  let C₁ := outputDerivativeSize P C R hC hR
  let V := flowRadius B S T S
  let M := C₁+3*(B*S)*B
  let A := flowRadius B S T (4*S+S+S)
  1+sobolevCoefficientAmplitude (Fin 3) 6 V (T*B)+
    sobolevCoefficientAmplitude (Fin 3) 6 V B+
    sobolevCoefficientAmplitude (Fin 3) 6 A M+
    sobolevCoefficientRadius (Fin 3) V+sobolevCoefficientRadius (Fin 3) A

variable (u : SmoothL2Field ℝ^3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
  (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The flow input given by the static velocity on the base horizon. -/
@[expose] def baseInput : Euler.BaseParent.Input :=
  Euler.BaseParent.ofInterval (amplitude P C R hC hR) (amplitude_pos P C R hC hR)
    (velocityCoefficient P u C R hC hR hu hdiv)
    (derivativeCoefficient P u C R hC hR hu hdiv)
    (coefficient_time P u C R hC hR hu hdiv)
    (fun t x ↦ by
      have he : ((velocityCoefficient P u C R hC hR hu hdiv).field t : ℝ^3 → ℝ^3)=
          fun y ↦ localVelocity P u C R hC hR hu hdiv (t,y) :=
        funext (velocityCoefficient_apply P u C R hC hR hu hdiv t)
      rw [he]
      exact localVelocity_divergence P u C R hC hR hu hdiv t x)
    (outputVelocitySize P C R) (outputRadius R)
    (outputVelocitySize_nonneg P C R hC hR) (outputRadius_pos R hR)
    (velocityCoefficient_bound P u C R hC hR hu hdiv)

/-- The flow input velocity is the static local velocity. -/
private theorem baseInput_field (t : Icc (0 : ℝ) (baseTime P C R hC hR)) (x : ℝ^3) :
    (baseInput P u C R hC hR hu hdiv).field.field t x=
      localVelocity P u C R hC hR hu hdiv (t,x) :=
  velocityCoefficient_apply P u C R hC hR hu hdiv (baseInclusion P C R hC hR t) x

/-- L² data for the base flow input, from the L² jet bounds of the static velocity and its time
derivative. -/
@[expose] def baseL2Data : Euler.BaseParent.L2Data (baseInput P u C R hC hR hu hdiv) where
  velocity t := localField P u C R hC hR hu hdiv (baseInclusion P C R hC hR t)
  derivative t := localDerivativeField P u C R hC hR hu hdiv (baseInclusion P C R hC hR t)
  velocity_match t x := by
    exact (localField_apply P u C R hC hR hu hdiv (baseInclusion P C R hC hR t) x).trans
      (baseInput_field P u C R hC hR hu hdiv t x).symm
  derivative_match t x :=
    localDerivativeField_apply P u C R hC hR hu hdiv (baseInclusion P C R hC hR t) x
  C := outputVelocitySize P C R
  S := outputRadius R
  C₁ := outputDerivativeSize P C R hC hR
  S₁ := outputRadius R
  C_nonneg := outputVelocitySize_nonneg P C R hC hR
  S_nonneg := (outputRadius_pos R hR).le
  C₁_nonneg := outputDerivativeSize_nonneg P C R hC hR
  S₁_nonneg := (outputRadius_pos R hR).le
  velocity_bound t := localField_bound P u C R hC hR hu hdiv (baseInclusion P C R hC hR t)
  derivative_bound t := localDerivativeField_bound P u C R hC hR hu hdiv
    (baseInclusion P C R hC hR t)

variable (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)

/-- The base parent at label scale `ell`. -/
@[expose] def baseParent : Parent := (baseInput P u C R hC hR hu hdiv).parent ell hell hell1

/-- Label data of the base parent. -/
@[expose] def baseLabelData : LabelData (baseParent P u C R hC hR hu hdiv ell hell hell1) :=
  (baseL2Data P u C R hC hR hu hdiv).labelData ell hell hell1

/-- The inverse particle map of the base parent. -/
@[expose] def baseInverse : ParticleInverse (baseParent P u C R hC hR hu hdiv ell hell hell1) :=
  (baseInput P u C R hC hR hu hdiv).particleInverse ell hell hell1

/-- The base parent velocity is the static velocity at the particle position. -/
theorem baseParent_velocity_match (t : Icc (0 : ℝ) (baseTime P C R hC hR)) (x : ℝ^3) :
    (baseParent P u C R hC hR hu hdiv ell hell hell1).velocity.field t x=
      localVelocity P u C R hC hR hu hdiv
        (t,(baseParent P u C R hC hR hu hdiv ell hell hell1).position t x) := by
  have h := (baseInput P u C R hC hR hu hdiv).parent_velocity ell hell hell1 t x
  exact h.trans (baseInput_field P u C R hC hR hu hdiv t _)

/-- The Euler evolution of the base parent: the static velocity, pressure and pressure force. -/
@[expose] def baseEvolution : Evolution (baseParent P u C R hC hR hu hdiv ell hell hell1) where
  inverse := baseInverse P u C R hC hR hu hdiv ell hell hell1
  velocity := localVelocity P u C R hC hR hu hdiv
  pressure := localPressure P u C R hC hR hu hdiv
  force t x := localForce P u C R hC hR hu hdiv (t,x)
  force_continuous := by
    have hc : Continuous (fun q : Icc (0 : ℝ) (baseTime P C R hC hR) × ℝ^3 ↦
        ((q.1 : ℝ),q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (localForce_joint_continuous P u C R hC hR hu hdiv).comp hc
  velocity_match := baseParent_velocity_match P u C R hC hR hu hdiv ell hell hell1
  velocity_differentiable t ht x := localVelocity_differentiableAt P u C R hC hR hu hdiv t
    ⟨ht.1,ht.2.trans_le (baseTime_le P C R hC hR)⟩ x
  pressure_differentiable t x :=
    (localPressure_smooth P u C R hC hR hu hdiv t).differentiable (by simp) x
  pressure_gradient t x := localPressure_gradient P u C R hC hR hu hdiv t x
  momentum_zero t ht x := localMomentum P u C R hC hR hu hdiv t
    ⟨ht.1,ht.2.trans_le (baseTime_le P C R hC hR)⟩ x
  divergence_zero t _ x := localVelocity_divergence P u C R hC hR hu hdiv t x

/-- At time zero the base parent velocity is the datum `u`. -/
theorem baseParent_initial_velocity (x : ℝ^3) :
    (baseParent P u C R hC hR hu hdiv ell hell hell1).velocity.field
      ⟨0,le_rfl,(baseTime_pos P C R hC hR).le⟩ x=u.field x := by
  have h := baseParent_velocity_match P u C R hC hR hu hdiv ell hell hell1
    ⟨0,le_rfl,(baseTime_pos P C R hC hR).le⟩ x
  have hz : (baseParent P u C R hC hR hu hdiv ell hell hell1).position
      ⟨0,le_rfl,(baseTime_pos P C R hC hR).le⟩ x=x := by
    change x+(baseParent P u C R hC hR hu hdiv ell hell hell1).displacement.field _ x=x
    rw [(baseParent P u C R hC hR hu hdiv ell hell hell1).initial,add_zero]
  erw [hz,localVelocity_initial] at h
  exact h

/-- An odd datum gives an odd base parent. -/
theorem oddData_baseParent (hodd : ∀ x, u.field (-x) = -u.field x) :
    OddData (baseParent P u C R hC hR hu hdiv ell hell hell1) := by
  apply (baseInput P u C R hC hR hu hdiv).oddData_parent _ ell hell hell1
  intro t x
  erw [baseInput_field,baseInput_field]
  exact localVelocity_odd P u C R hC hR hu hdiv hodd t x

end Euler.Static
