/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Guards
import Euler.Construction.Stage.Bounds.PhysicalBounds
public import Euler.Construction.Parent.Geometry.ForwardChoice
public import Euler.Construction.Stage.InitialInput
import Euler.Construction.Parent.Forward.NormalParameters

/-!
# Packet inputs at each stage

The packet construction of §3 takes as input a restricted parent, its labels, low bounds, frame
and geometric guards. `joinedInput` supplies these at a stage `n ≠ 0` and `forwardInput` at
`n = 0`. Each comes with the source-only cap on the parameter size and the chosen frequency guard
of §5.5.

## Main definitions

* `EulerPacketInduction.Stage.joinedInput`: the joined packet input at a stage `n ≠ 0`.
* `EulerPacketInduction.Stage.forwardInput`: the forward packet input at stage zero.

## Main results

* `EulerPacketInduction.Stage.joinedInput_parameterSize`,
  `EulerPacketInduction.Stage.forwardInput_parameterSize`: the parameter size is at most the
  source envelope.
* `EulerPacketInduction.Stage.joinedInput_frequency`,
  `EulerPacketInduction.Stage.forwardInput_frequency`: the inputs satisfy the frequency guard.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13 and 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.GeometryForwardInput

open Real Euler.ParentInitializedRadius EulerMeanHarmonic

/-- The parameter size of a packet input is at least one. -/
private theorem parameterSize_one {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (I : GeometryForwardInput U) : 1 ≤ I.parameterSize := by
  have hL : 0 ≤ I.low.L :=
    (mul_nonneg boundaryLocalizationC1_nonneg I.low.Bc_nonneg).trans I.low.L_lower
  have hb := parameterSize_bounds I.label.K 0 I.parent.T⁻¹
    I.frame.growthCost I.low.L I.geometry.δ ‖I.geometry.initialCoordinate‖
    (zero_le_one.trans I.label.K_one) le_rfl (inv_nonneg.mpr I.parent.T_pos.le)
    I.geometry.growth_constant_pos.le hL I.delta_pos (norm_nonneg _)
  exact hb.1.trans (le_add_of_nonneg_right I.geometry.child_nonneg)

end Euler.ParentPacketFrames.GeometryForwardInput

namespace EulerPacketInduction.Stage

open Set Real Euler.ParentPacketFrames Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry
  Euler.PacketSupport Euler.PacketLowConstants Euler.PacketInductionScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.ParentNeighborThreshold
  Euler.NormalPacketParameters

section Joined

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} {n : ℕ} (P : Stage S n)
  (hn : n ≠ 0) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The joined packet input at a stage `n ≠ 0`. -/
@[expose] def joinedInput : Euler.PacketInitial.Input (referencePlane (P.joinedNormal hn)) where
  parent := P.restrictedParent
  label := P.restrictedState.labels
  low := P.restrictedLow
  normal := P.joinedNormal hn
  normal_unit := P.joinedNormal_unit hn
  coordinates := LinearIsometryEquiv.refl ℝ (referencePlane (P.joinedNormal hn))
  support := support
  support_compact := compact
  historyTime := P.time
  history_pos := P.time_pos hn
  history_lt := P.time_lt_nextHorizon
  total_le_one := P.nextHorizon_le_one
  frame := P.joinedFrame hn
  geometry := P.joinedGuards hn hq hB
  halfBall := by rw [P.joinedGuards_radius]; norm_num
  neighborhood := Metric.ball 0 (1/2 : ℝ)
  neighborhood_measurable := Metric.isOpen_ball.measurableSet
  neighborhood_open := Metric.isOpen_ball
  support_subset := subset_halfBall
  neighborhood_bound :=
      fun x hx ↦ le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  cutoff_support := subset_rfl
  delta_pos := by rw [P.joinedGuards_delta]; exact S.spike_pos n
  delta_le_one := by rw [P.joinedGuards_delta]; exact S.spike_le_one n
  child_pos := by rw [P.joinedGuards_shear]; exact zero_lt_one.trans_le (S.one_le_shear n)

/-- The parent of the joined input is the restricted parent. -/
@[simp] theorem joinedInput_parent : (P.joinedInput hn hq hB).parent=P.restrictedParent := by rfl
/-- The label data of the joined input are those of the restricted state. -/
@[simp] theorem joinedInput_label : (P.joinedInput hn hq hB).label=P.restrictedState.labels := by
  rfl
/-- The low bounds of the joined input are the restricted low bounds. -/
@[simp] theorem joinedInput_low : (P.joinedInput hn hq hB).low=P.restrictedLow := by rfl
/-- The frame of the joined input is the joined frame. -/
@[simp] theorem joinedInput_frame : (P.joinedInput hn hq hB).frame=P.joinedFrame hn := by rfl
/-- The guards of the joined input are the joined guards. -/
@[simp] theorem joinedInput_geometry : (P.joinedInput hn hq hB).geometry=P.joinedGuards hn hq hB :=
    by rfl

/-- The joined parameter size is at most the source envelope. -/
theorem joinedInput_parameterSize : (P.joinedInput hn hq hB).parameterSize ≤ envelope S.J 4 S.X n :=
  P.restrictedState.labels.normalParameterSize_bound P.restrictedLow
    (P.joinedNormal hn) (P.joinedNormal_unit hn)
    (LinearIsometryEquiv.refl ℝ (referencePlane (P.joinedNormal hn))) support compact
    P.time (P.time_pos hn) P.time_lt_nextHorizon (P.joinedFrame hn) (P.joinedGuards hn hq hB)
    S.J S.D (by have h := S.stage_large; omega) 4 S.X (by norm_num) S.one_le_X n
    P.time⁻¹ P.restrictedParent.T⁻¹ S.normalForm.initial_shear S.normalForm.initial_frequency
        P.label_eq.le
    (P.time_reciprocal hn) P.restricted_horizon_reciprocal P.core_cap P.boundary_eq rfl rfl
    (((P.joinedFrame_horizon hn).trans P.restrictedFrame_horizon).le.trans
      P.source_stage.horizon_le_Theta)
    (P.joinedGuards_delta hn hq hB) (P.joinedGuards_shear hn hq hB)
    ((P.joinedFrame_shear hn).trans P.frame_shear)

/-- The joined input satisfies the frequency guard. -/
theorem joinedInput_frequency : (P.joinedInput hn hq hB).FrequencyGuard (frequency S.J S.X n) :=
  S.source_frequency n _ (P.joinedInput hn hq hB).parameterSize_one
    (P.joinedInput_parameterSize hn hq hB)

/-- The joined input has bounded normalized tilt. -/
theorem joinedInput_sigma_bound :
    (P.joinedInput hn hq hB).frame.sigma*scaleSequence S.J S.X n ≤ 2 := by
  change (P.joinedFrame hn).sigma*scaleSequence S.J S.X n ≤ 2
  rw [P.joinedFrame_sigma]
  exact P.normalized_sigma

/-- The joined input has the prescribed support scale. -/
theorem joinedInput_scale : (P.joinedInput hn hq hB).parent.ell=supportScale S.J S.X n := P.scale_eq

end Joined

section Forward

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : Stage S 0)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The forward packet input at stage zero. -/
@[expose] def forwardInput : GeometryForwardInput (referencePlane P.forwardNormal) where
  parent := P.restrictedParent
  label := P.restrictedState.labels
  low := P.restrictedLow
  normal := P.forwardNormal
  normal_unit := P.forwardNormal_unit
  coordinates := LinearIsometryEquiv.refl ℝ (referencePlane P.forwardNormal)
  support := support
  support_compact := compact
  total_le_one := P.nextHorizon_le_one
  frame := P.forwardFrame
  geometry := P.forwardGuards hq hB
  halfBall := by rw [P.forwardGuards_radius]; norm_num
  neighborhood := Metric.ball 0 (1/2 : ℝ)
  neighborhood_measurable := Metric.isOpen_ball.measurableSet
  neighborhood_open := Metric.isOpen_ball
  support_subset := subset_halfBall
  neighborhood_bound :=
      fun x hx ↦ le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  cutoff_support := subset_rfl
  delta_pos := by rw [P.forwardGuards_delta]; exact S.spike_pos 0
  delta_le_one := by rw [P.forwardGuards_delta]; exact S.spike_le_one 0
  child_pos := by rw [P.forwardGuards_shear]; exact zero_lt_one.trans_le (S.one_le_shear 0)

/-- The parent of the forward input is the restricted parent. -/
@[simp] theorem forwardInput_parent : (P.forwardInput hq hB).parent=P.restrictedParent := by rfl
/-- The label data of the forward input are those of the restricted state. -/
@[simp] theorem forwardInput_label : (P.forwardInput hq hB).label=P.restrictedState.labels := by rfl
/-- The low bounds of the forward input are the restricted low bounds. -/
@[simp] theorem forwardInput_low : (P.forwardInput hq hB).low=P.restrictedLow := by rfl
/-- The frame of the forward input is the forward frame. -/
@[simp] theorem forwardInput_frame : (P.forwardInput hq hB).frame=P.forwardFrame := by rfl
/-- The guards of the forward input are the forward guards. -/
@[simp] theorem forwardInput_geometry : (P.forwardInput hq hB).geometry=P.forwardGuards hq hB := by
  rfl

/-- The forward parameter size is at most the source envelope. -/
private theorem forwardInput_parameterSize :
    (P.forwardInput hq hB).parameterSize ≤ envelope S.J 4 S.X 0 :=
  P.restrictedState.labels.forwardNormalParameterSize_bound P.restrictedLow
    P.forwardNormal P.forwardNormal_unit
    (LinearIsometryEquiv.refl ℝ (referencePlane P.forwardNormal)) support compact
    P.forwardFrame (P.forwardGuards hq hB) S.J S.D (by have h := S.stage_large; omega)
    4 S.X (by norm_num) S.one_le_X 0 P.restrictedParent.T⁻¹
    S.normalForm.initial_shear S.normalForm.initial_frequency P.label_eq.le
    P.restricted_horizon_reciprocal
    P.core_cap P.boundary_eq
    ((P.forwardFrame_horizon.trans P.restrictedFrame_horizon).le.trans
      P.source_stage.horizon_le_Theta)
    (P.forwardGuards_delta hq hB) (P.forwardGuards_shear hq hB)
    (P.forwardFrame_shear.trans P.frame_shear)

/-- The forward input satisfies the frequency guard. -/
theorem forwardInput_frequency : (P.forwardInput hq hB).FrequencyGuard (frequency S.J S.X 0) :=
  S.source_frequency 0 _ (P.forwardInput hq hB).parameterSize_one
      (P.forwardInput_parameterSize hq hB)

/-- The forward input has the prescribed support scale. -/
theorem forwardInput_scale : (P.forwardInput hq hB).parent.ell=supportScale S.J S.X 0 := P.scale_eq

end Forward

end EulerPacketInduction.Stage
