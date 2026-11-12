/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Stage.Geometry

public import Euler.Construction.Stage
public import Euler.Construction.Parent.Renewal.StageHorizon

/-!
# The next activation and the restricted parent

The next target time is `t_{n+1} = t_n + step` and the next horizon is `t_{n+1} + 2W_{n+1}`, as in
(5.8). Both come from the current frame. The parent is restricted to this horizon before the
next packet is added. Restriction keeps the Euler state, the low bounds and the frame.

## Main definitions

* `EulerPacketInduction.Stage.step`, `EulerPacketInduction.Stage.nextTime`,
  `EulerPacketInduction.Stage.nextHorizon`: the step, the next target time and the next horizon.
* `EulerPacketInduction.Stage.restrictedParent`, `EulerPacketInduction.Stage.restrictedState`,
  `EulerPacketInduction.Stage.restrictedLow`, `EulerPacketInduction.Stage.restrictedFrame`: the
  parent, state, low bounds and frame restricted to the next horizon.

## Main results

* `EulerPacketInduction.Stage.step_bounds`: the step lies between `W_n/6` and `2W_n/3`.
* `EulerPacketInduction.Stage.nextHorizon_lt`: the next horizon is before the current horizon.
* `EulerPacketInduction.Stage.nextTime_lower`: the next time is at least a twelfth of the base
  horizon.
* `EulerPacketInduction.Stage.physical_target_eq_nextTime`: the physical target time is the next
  time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.9 and 15.3.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Real Euler.ParentPacketFrames Euler.PacketSourceGeometry Euler.PacketInductionScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketNestedHorizons
  Euler.PacketBaseGuardScales Euler.PacketScaleGeometry Euler.PacketMovingFrame
  Euler.TimeIntervalRestriction

variable {c B : ℝ} {S : Scales c B} {n : ℕ} (P : Stage S n)

/-- The step length from the current frame. -/
def step : ℝ :=
  stepLength S.J S.X (fun _ ↦ P.frame.a) (fun _ ↦ P.frame.sigma^2) n

/-- The next target time. -/
def nextTime : ℝ := P.time+P.step

/-- The next horizon. -/
@[expose] def nextHorizon : ℝ := P.nextTime+2*timeWidth S.J S.X (n+1)

/-- The step lies between `W_n/6` and `2W_n/3`. -/
theorem step_bounds : timeWidth S.J S.X n/6 ≤ P.step ∧
    P.step ≤ 2*timeWidth S.J S.X n/3 :=
  activation_time_bounds P.coupling_bounds.1 P.coupling_bounds.2
    (previousShear_pos S.J S.x_pos n) (zero_lt_one.trans_le (S.one_le_scaleSequence n))
    (zero_le_one.trans (S.one_le_scaleSequence (n+1))) P.tilt_lower P.tilt_upper

/-- The step is positive. -/
theorem step_pos : 0 < P.step :=
  (div_pos (timeWidth_pos S.J S.one_le_J S.x_pos n) (by norm_num)).trans_le P.step_bounds.1

/-- The current time is before the next time. -/
private theorem time_lt_nextTime : P.time < P.nextTime := lt_add_of_pos_right _ P.step_pos

/-- The next time is positive. -/
theorem nextTime_pos : 0 < P.nextTime := P.time_nonneg.trans_lt P.time_lt_nextTime

/-- The next time is before the next horizon. -/
private theorem nextTime_lt_nextHorizon : P.nextTime < P.nextHorizon :=
  lt_add_of_pos_right _ (mul_pos (by norm_num) (timeWidth_pos S.J S.one_le_J S.x_pos (n+1)))

/-- The current time is before the next horizon. -/
theorem time_lt_nextHorizon : P.time < P.nextHorizon :=
  P.time_lt_nextTime.trans P.nextTime_lt_nextHorizon

/-- The next horizon is positive. -/
theorem nextHorizon_pos : 0 < P.nextHorizon :=
  P.nextTime_pos.trans P.nextTime_lt_nextHorizon

/-- The next horizon is before the current horizon. -/
private theorem nextHorizon_lt : P.nextHorizon < P.parent.T := by
  have hstep := P.step_bounds.2
  have hwidth := P.source_stage.next_width
  have hpos := timeWidth_pos S.J S.one_le_J S.x_pos n
  rw [P.horizon_eq]
  dsimp only [nextHorizon, nextTime]
  linarith only [hstep, hwidth, hpos]

/-- The next horizon is at most the current horizon. -/
theorem nextHorizon_le : P.nextHorizon ≤ P.parent.T := P.nextHorizon_lt.le

/-- The next horizon is at most the base horizon. -/
theorem nextHorizon_le_base : P.nextHorizon ≤ baseHorizon S.J S.X :=
  P.nextHorizon_le.trans P.horizon_le

/-- The next horizon is at most one. -/
theorem nextHorizon_le_one : P.nextHorizon ≤ 1 := P.nextHorizon_le_base.trans S.time_small

/-- The next time is at least a twelfth of the base horizon. -/
theorem nextTime_lower : baseHorizon S.J S.X/12 ≤ P.nextTime := by
  by_cases hn : n=0
  · subst n
    have ht := P.time_zero rfl
    have hs := P.step_bounds.1
    rw [baseHorizon_eq_timeWidth S.J S.x_pos]
    dsimp only [nextTime]
    linarith only [ht, hs]
  · exact (P.time_lower hn).trans P.time_lt_nextTime.le

/-- The next horizon exceeds a twelfth of the base horizon. -/
theorem nextHorizon_lower : baseHorizon S.J S.X/12 < P.nextHorizon :=
  P.nextTime_lower.trans_lt P.nextTime_lt_nextHorizon

/-- The physical target time is the next time. -/
theorem physical_target_eq_nextTime :
    physicalTime P.time P.frame.a P.frame.epsilon
      (scaleSequence S.J S.X (n+1)/P.frame.sigma)=P.nextTime := by
  exact P.frame.target_on_scales S.J S.X (fun _ ↦ P.frame.a) (fun _ ↦ P.frame.sigma^2) n
    P.coupling_pos.le (sq_nonneg _) rfl P.frame_shear
    (sqrt_sq P.sigma_nonneg).symm

/-- The parent restricted to the next horizon. -/
@[expose] def restrictedParent : Parent :=
  P.parent.restrictTime P.nextHorizon P.nextHorizon_pos P.nextHorizon_le

/-- The Euler state restricted to the next horizon. -/
@[expose] def restrictedState : SmoothState P.restrictedParent :=
  P.state.restrictTime P.nextHorizon P.nextHorizon_pos P.nextHorizon_le

/-- The low bounds restricted to the next horizon. -/
@[expose] def restrictedLow : LowBounds P.restrictedParent :=
  P.low.restrictTime P.nextHorizon P.nextHorizon_pos P.nextHorizon_le

/-- The parent frame restricted to the next horizon. -/
@[expose] def restrictedFrame : ParentFrame (frameData P.restrictedParent) P.time :=
  P.frame.restrictTime P.nextHorizon P.nextHorizon_pos P.nextHorizon_le P.time_nonneg

/-- The restricted parent lives until the next horizon. -/
@[simp] theorem restrictedParent_time : P.restrictedParent.T=P.nextHorizon := by rfl
/-- The restricted parent has the localization length of the parent. -/
@[simp] theorem restrictedParent_scale : P.restrictedParent.ell=P.parent.ell := by rfl
/-- The restricted state has the label constant of the state. -/
@[simp] theorem restrictedState_label : P.restrictedState.labels.K=P.state.labels.K := by rfl
/-- The restricted low bounds have the exterior strain bound `Be`. -/
@[simp] theorem restrictedLow_exterior : P.restrictedLow.Be=P.low.Be := by rfl
/-- The restricted low bounds have the core strain bound `Bc`. -/
@[simp] theorem restrictedLow_core : P.restrictedLow.Bc=P.low.Bc := by rfl
/-- The restricted low bounds have the curvature bound `K`. -/
@[simp] theorem restrictedLow_pressure : P.restrictedLow.K=P.low.K := by rfl
/-- The restricted low bounds have the boundary coefficient `L`. -/
@[simp] theorem restrictedLow_boundary : P.restrictedLow.L=P.low.L := by rfl
/-- The restricted low bounds have the core radius `r`. -/
@[simp] theorem restrictedLow_radius : P.restrictedLow.r=P.low.r := by rfl
/-- The restricted frame has the coupling `a` of the frame. -/
@[simp] theorem restrictedFrame_a : P.restrictedFrame.a=P.frame.a := by rfl
/-- The restricted frame has the tilt root `σ` of the frame. -/
@[simp] theorem restrictedFrame_sigma : P.restrictedFrame.sigma=P.frame.sigma := by rfl
/-- The restricted frame has the activation shear of the frame. -/
@[simp] theorem restrictedFrame_shear : P.restrictedFrame.shear=P.frame.shear := by rfl
/-- The restricted frame has the bound `G` of the frame. -/
@[simp] theorem restrictedFrame_G : P.restrictedFrame.G=P.frame.G := by rfl
/-- The restricted frame has the remainder bound of the frame. -/
@[simp] theorem restrictedFrame_error : P.restrictedFrame.error=P.frame.error := by rfl
/-- The restricted frame has the older gradient `B` of the frame. -/
@[simp] theorem restrictedFrame_B : P.restrictedFrame.B=P.frame.B := by rfl
/-- The restricted frame has the ray `m` of the frame. -/
@[simp] theorem restrictedFrame_m : P.restrictedFrame.m=P.frame.m := by rfl
/-- The restricted frame has the velocity `v` of the frame. -/
@[simp] theorem restrictedFrame_v : P.restrictedFrame.v=P.frame.v := by rfl

/-- The horizon of the restricted frame. -/
theorem restrictedFrame_horizon :
    P.restrictedFrame.horizon=Euler.PacketSourceScaleGuards.horizon S.J S.X
      P.frame.a (P.frame.sigma^2) n :=
  P.frame.restricted_horizon_on_scales S.J S.X S.x_pos
    (fun _ ↦ P.frame.a) (fun _ ↦ P.frame.sigma^2) n P.coupling_pos
    (sq_pos_of_pos P.sigma_pos) rfl P.frame_shear
    P.nextHorizon P.nextHorizon_pos P.nextHorizon_le P.time_nonneg rfl

/-- The restricted parent keeps the strain bound. -/
theorem restricted_strain_bound (t : Icc (0 : ℝ) P.restrictedParent.T) (x : ℝ^3) :
    ‖P.restrictedParent.strain.field t x‖ ≤
      Euler.PacketLowConstants.gradientConstant*previousShear S.J S.X n := by
  rw [show P.restrictedParent.strain.field t x=P.parent.strain.field
    (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le t) x from
      P.parent.restrictTime_strain P.nextHorizon P.nextHorizon_pos P.nextHorizon_le t x]
  exact P.strain_bound _ _

/-- The restricted parent keeps the curvature bound. -/
theorem restricted_curvature_bound (t : Icc (0 : ℝ) P.restrictedParent.T) (x : ℝ^3) :
    ‖P.restrictedParent.curvature.field t x‖ ≤
      Euler.PacketLowConstants.hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n := by
  rw [show P.restrictedParent.curvature.field t x=P.parent.curvature.field
    (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le t) x from
      P.parent.restrictTime_curvature P.nextHorizon P.nextHorizon_pos P.nextHorizon_le t x]
  exact P.curvature_bound _ _

end EulerPacketInduction.Stage
