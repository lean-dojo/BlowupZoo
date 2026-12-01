/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Restriction
public import Euler.Construction.Parent.Geometry.StageDirection

/-!
# The next packet geometry

At stage `n` the next packet is built over the restricted parent (§5.7). Its activation normal,
data and frame come from the current parent frame, and its history bounds from the stage bounds
(5.4). For `n ≠ 0` the joined geometry activates at the stage time. For `n = 0` the forward
geometry uses the cross direction of the frame at time zero.

## Main definitions

* `Euler.PacketSourceGeometry.ParentFrame.changeActivation`: a parent frame transported along an
  equality of activation times.
* `EulerPacketInduction.Stage.joinedNormal`, `EulerPacketInduction.Stage.joinedData`,
  `EulerPacketInduction.Stage.joinedFrame`, `EulerPacketInduction.Stage.joinedHistory`: the
  normal, data, frame and history of the joined packet for `n ≠ 0`.
* `EulerPacketInduction.Stage.forwardNormal`, `EulerPacketInduction.Stage.forwardData`,
  `EulerPacketInduction.Stage.forwardFrame`: the normal, data and frame of the forward packet for
  `n = 0`.

## Main results

* `EulerPacketInduction.Stage.one_le_previousShear_mul_time`: for `n ≠ 0` the activation time is at
  least the inverse previous shear.
* `EulerPacketInduction.Stage.joined_history_strain`,
  `EulerPacketInduction.Stage.joined_history_hessian`: the strain and Hessian bounds on the joined
  history.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.PacketSourceGeometry.ParentFrame

open Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {s t : ℝ} (P : ParentFrame D s) (h : s = t)

/-- Change the activation time along an equality, retaining the frame's data and transporting
only its interval-dependent proof fields. -/
@[expose] def changeActivation : ParentFrame D t where
  B := P.B
  B₁ := P.B₁
  m := P.m
  v := P.v
  c := P.c
  G := P.G
  error := P.error
  G_lower := P.G_lower
  error_nonneg := P.error_nonneg
  B_derivative := by cases h; exact P.B_derivative
  ray_equation := by cases h; exact P.ray_equation
  velocity_equation := by cases h; exact P.velocity_equation
  ray_nonzero := by cases h; exact P.ray_nonzero
  velocity_nonzero := by cases h; exact P.velocity_nonzero
  tangent := by cases h; exact P.tangent
  B_bound := by cases h; exact P.B_bound
  B₁_bound := by cases h; exact P.B₁_bound
  remainder_bound := by cases h; exact P.remainder_bound

/-- Changing the activation time keeps the coupling `a`. -/
@[simp] theorem changeActivation_a : (P.changeActivation h).a=P.a := by cases h; rfl
/-- Changing the activation time keeps the tilt root `σ`. -/
@[simp] theorem changeActivation_sigma : (P.changeActivation h).sigma=P.sigma := by cases h; rfl
/-- Changing the activation time keeps the activation shear. -/
@[simp] theorem changeActivation_shear : (P.changeActivation h).shear=P.shear := by cases h; rfl
/-- Changing the activation time keeps the bound `G`. -/
@[simp] theorem changeActivation_G : (P.changeActivation h).G=P.G := by cases h; rfl
/-- Changing the activation time keeps the remainder bound. -/
@[simp] theorem changeActivation_error : (P.changeActivation h).error=P.error := by cases h; rfl
@[simp] private theorem changeActivation_horizon : (P.changeActivation h).horizon=P.horizon :=
    by cases h; rfl
/-- Changing the activation time keeps the older gradient `B`. -/
@[simp] theorem changeActivation_B : (P.changeActivation h).B=P.B := by cases h; rfl
/-- Changing the activation time keeps the ray `m`. -/
@[simp] theorem changeActivation_m : (P.changeActivation h).m=P.m := by cases h; rfl
end Euler.PacketSourceGeometry.ParentFrame


namespace Euler.PacketInductionScales.Scales

open Real Euler.PacketSourceScaleSequence

variable {c B : ℝ} (S : Scales c B)

/-- The previous shear is monotone in the stage index. -/
private theorem previousShear_monotone : Monotone (previousShear S.J S.X) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp := S.one_le_previousShear n
  have hs := S.shear_separation n
  change previousShear S.J S.X n ≤ shear S.J S.X n
  nlinarith only [hp, hs, sq_nonneg (previousShear S.J S.X n-1)]

/-- For `n ≠ 0` the previous shear is at least `2X^{1000}`. -/
private theorem previousShear_double_base {n : ℕ} (hn : n ≠ 0) :
    2*S.X^1000 ≤ previousShear S.J S.X n := by
  have hm := S.previousShear_monotone (show 1 ≤ n by omega)
  have hs := S.shear_separation 0
  have hp := S.one_le_previousShear 0
  change shear S.J S.X 0 ≤ previousShear S.J S.X n at hm
  change (S.X^1000)^2 ≤ shear S.J S.X 0/4 at hs
  change 1 ≤ S.X^1000 at hp
  nlinarith only [hm, hs, hp, sq_nonneg (S.X^1000-1)]

end Euler.PacketInductionScales.Scales


namespace EulerPacketInduction.Stage

open Set Real InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames
  Euler.PacketSourceGeometry Euler.TransversePacketProvider Euler.TransverseFrameCoordinates
  Euler.PacketInductionScales Euler.PacketSourceScaleSequence Euler.PacketLowConstants
  Euler.TimeIntervalRestriction

section General

variable {c B : ℝ} {S : Scales c B} {n : ℕ} (P : Stage S n)

/-- For `n ≠ 0` the activation time is at least the inverse previous shear. -/
theorem one_le_previousShear_mul_time (hn : n ≠ 0) : 1 ≤ previousShear S.J S.X n*P.time := by
  have hi : P.time⁻¹ ≤ previousShear S.J S.X n :=
    (P.time_reciprocal hn).trans
      ((Euler.PacketSourceParameterScales.base_inverse_time_le S.J S.one_le_J S.X S.one_le_X).trans
        (S.previousShear_double_base hn))
  exact (div_le_iff₀ (P.time_pos hn)).mp (by simpa only [one_div] using hi)

/-- The activation normal of the joined packet. -/
@[expose] def joinedNormal (hn : n ≠ 0) : ℝ^3 :=
  P.restrictedFrame.activationNormal (P.time_pos hn) P.time_lt_nextHorizon

/-- The activation normal is a unit vector. -/
theorem joinedNormal_unit (hn : n ≠ 0) : ‖P.joinedNormal hn‖=1 :=
  P.restrictedFrame.activationNormal_unit (P.time_pos hn) P.time_lt_nextHorizon

/-- The transverse data of the joined packet. -/
@[expose] def joinedData (hn : n ≠ 0) : Data (referencePlane (P.joinedNormal hn)) :=
  P.restrictedFrame.activationData (P.time_pos hn) P.time_lt_nextHorizon

/-- The parent frame of the joined packet. -/
@[expose] def joinedFrame (hn : n ≠ 0) : ParentFrame (P.joinedData hn) P.time :=
  P.restrictedFrame.activationFrame (P.time_pos hn) P.time_lt_nextHorizon

/-- The history data of the joined packet. -/
@[expose] def joinedHistory (hn : n ≠ 0) :
    HistoryData ((P.joinedData hn).initial P.time (P.time_pos hn) P.time_lt_nextHorizon.le) :=
  P.restrictedFrame.activationHistory (P.time_pos hn) P.time_lt_nextHorizon P.restrictedLow

/-- The joined frame has the coupling `a` of the stage frame. -/
@[simp] theorem joinedFrame_a (hn : n ≠ 0) : (P.joinedFrame hn).a=P.frame.a :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).1.trans
    P.restrictedFrame_a
/-- The joined frame has the tilt root `σ` of the stage frame. -/
@[simp] theorem joinedFrame_sigma (hn : n ≠ 0) : (P.joinedFrame hn).sigma=P.frame.sigma :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).2.1.trans
    P.restrictedFrame_sigma
/-- The joined frame has the activation shear of the stage frame. -/
@[simp] theorem joinedFrame_shear (hn : n ≠ 0) : (P.joinedFrame hn).shear=P.frame.shear :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).2.2.1.trans
    P.restrictedFrame_shear
/-- The joined frame has the bound `G` of the stage frame. -/
@[simp] theorem joinedFrame_G (hn : n ≠ 0) : (P.joinedFrame hn).G=P.frame.G :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).2.2.2.2.2.1.trans
    P.restrictedFrame_G
/-- The joined frame has the remainder bound of the stage frame. -/
@[simp] theorem joinedFrame_error (hn : n ≠ 0) : (P.joinedFrame hn).error=P.frame.error :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).2.2.2.2.2.2.trans
    P.restrictedFrame_error
/-- The joined frame has the horizon of the restricted frame. -/
@[simp] theorem joinedFrame_horizon (hn : n ≠ 0) :
    (P.joinedFrame hn).horizon=P.restrictedFrame.horizon :=
  (P.restrictedFrame.activation_parameters (P.time_pos hn) P.time_lt_nextHorizon).2.2.2.2.1

/-- The strain bound on the joined history. -/
theorem joined_history_strain (hn : n ≠ 0) :
    ‖Euler.TransverseSourceCoefficientPath.pathEvaluation 0
      ((P.joinedData hn).initial P.time (P.time_pos hn) P.time_lt_nextHorizon.le).M.field‖ ≤
      gradientConstant*previousShear S.J S.X n := by
  apply (ContinuousMap.norm_le _ (mul_nonneg gradient_nonneg
    (zero_le_one.trans (S.one_le_previousShear n)))).2
  intro t
  change ‖P.restrictedParent.strain.field
    (initialInclusion P.restrictedParent.T P.time P.time_lt_nextHorizon.le t) 0‖ ≤ _
  exact P.restricted_strain_bound
    (initialInclusion P.restrictedParent.T P.time P.time_lt_nextHorizon.le t) 0

/-- The Hessian bound on the joined history. -/
theorem joined_history_hessian (hn : n ≠ 0) :
    ‖(P.joinedHistory hn).coefficients.labelHessian 0‖ ≤
      hessianConstant*(previousShear S.J S.X n)^2 := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hessian_nonneg (sq_nonneg _))).2
  intro t
  change ‖P.restrictedParent.curvature.field
    (initialInclusion P.restrictedParent.T P.time P.time_lt_nextHorizon.le t) 0‖ ≤ _
  have hp := P.restricted_curvature_bound
    (initialInclusion P.restrictedParent.T P.time P.time_lt_nextHorizon.le t) 0
  have hm := mul_le_mul_of_nonneg_left (S.olderShear_le n)
    (mul_nonneg hessian_nonneg (zero_le_one.trans (S.one_le_previousShear n)))
  exact hp.trans (by nlinarith only [hm])

end General

section ForwardData

variable {c B : ℝ} {S : Scales c B} (P : Stage S 0)

/-- The restricted frame at activation time zero. -/
@[expose] def zeroFrame : ParentFrame (frameData P.restrictedParent) 0 :=
  P.restrictedFrame.changeActivation (P.time_zero rfl)

/-- The normal of the forward packet, the cross direction of the zero frame. -/
@[expose] def forwardNormal : ℝ^3 := P.zeroFrame.crossDirection

/-- The forward normal is a unit vector. -/
theorem forwardNormal_unit : ‖P.forwardNormal‖=1 :=
  P.zeroFrame.crossDirection_unit P.restrictedParent.T_pos.le

/-- The transverse data of the forward packet. -/
@[expose] def forwardData : Data (referencePlane P.forwardNormal) := P.zeroFrame.forwardData

/-- The parent frame of the forward packet. -/
@[expose] def forwardFrame : ParentFrame P.forwardData 0 := P.zeroFrame.forwardFrame

/-- The forward frame has the coupling `a` of the stage frame. -/
@[simp] theorem forwardFrame_a : P.forwardFrame.a=P.frame.a :=
  P.zeroFrame.forward_parameters.1.trans
    ((P.restrictedFrame.changeActivation_a (P.time_zero rfl)).trans P.restrictedFrame_a)

/-- The forward frame has the tilt root `σ` of the stage frame. -/
@[simp] theorem forwardFrame_sigma : P.forwardFrame.sigma=P.frame.sigma :=
  P.zeroFrame.forward_parameters.2.1.trans
    ((P.restrictedFrame.changeActivation_sigma (P.time_zero rfl)).trans P.restrictedFrame_sigma)

/-- The forward frame has the activation shear of the stage frame. -/
@[simp] theorem forwardFrame_shear : P.forwardFrame.shear=P.frame.shear :=
  P.zeroFrame.forward_parameters.2.2.1.trans
    ((P.restrictedFrame.changeActivation_shear (P.time_zero rfl)).trans P.restrictedFrame_shear)

/-- The forward frame has the bound `G` of the stage frame. -/
@[simp] theorem forwardFrame_G : P.forwardFrame.G=P.frame.G :=
  P.zeroFrame.forward_parameters.2.2.2.2.2.1.trans
    ((P.restrictedFrame.changeActivation_G (P.time_zero rfl)).trans P.restrictedFrame_G)

/-- The forward frame has the remainder bound of the stage frame. -/
@[simp] theorem forwardFrame_error : P.forwardFrame.error=P.frame.error :=
  P.zeroFrame.forward_parameters.2.2.2.2.2.2.trans
    ((P.restrictedFrame.changeActivation_error (P.time_zero rfl)).trans P.restrictedFrame_error)

/-- The forward frame has the horizon of the restricted frame. -/
@[simp] theorem forwardFrame_horizon : P.forwardFrame.horizon=P.restrictedFrame.horizon :=
  P.zeroFrame.forward_parameters.2.2.2.2.1.trans
    (P.restrictedFrame.changeActivation_horizon (P.time_zero rfl))

end ForwardData

end EulerPacketInduction.Stage
