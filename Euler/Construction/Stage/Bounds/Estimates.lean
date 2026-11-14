/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Stage.Geometry.PressureCosts

public import Euler.Construction.Stage.Guards
import Euler.Construction.Parent.Renewal.ScaleApplication

/-!
# Stage costs for the joined and forward steps

The induction of §5.7 needs, at each stage, bounds on the horizon, the bad-time cost, the initial
increment, the pressure cost and the frame renewal errors. They follow from the stage guards,
once for the joined step (`t₀ > 0`) and once for the forward step (`t₀ = 0`). The bounds are the
fixed budgets of §5.5.

## Main results

* `EulerPacketInduction.Stage.history_inverse_shear`: the inverse activation time is at most the
  previous shear.
* `EulerPacketInduction.Stage.joined_bad_cost`, `EulerPacketInduction.Stage.joined_initial_cost`,
  `EulerPacketInduction.Stage.joined_pressure_cost`: the bad-time, initial and pressure costs of
  the joined step are within the budgets.
* `EulerPacketInduction.Stage.joined_renewal_errors`,
  `EulerPacketInduction.Stage.forward_renewal_errors`: the coupling and tilt errors of the renewal
  are at most the renewal cost.
* `EulerPacketInduction.Stage.forward_bad_cost`, `EulerPacketInduction.Stage.forward_initial_cost`,
  `EulerPacketInduction.Stage.forward_pressure_cost`: the same costs for the forward step.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.5 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 15.2 to 15.5 and 17.2.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Real Euler.ParentPacketFrames Euler.PacketSourceGeometry Euler.TransverseFrameCoordinates
  Euler.PacketInductionScales Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence
  Euler.PacketSourceScaleNormalForm Euler.PacketSourceScales Euler.PacketLowConstants
  Euler.PacketPressureScale Euler.PacketGeometryLowBounds Euler.ParentRenewalScale
  Euler.ParentNeighborThreshold Euler.PacketSupport

section Joined

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} {n : ℕ} (P : Stage S n)
  (hn : n ≠ 0) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

local notation "G" => P.joinedGuards hn hq hB
local notation "R" => LinearIsometryEquiv.refl ℝ (referencePlane (P.joinedNormal hn))

/-- The joined horizon is bounded by the source horizon. -/
private theorem joined_horizon_bound :
    (P.joinedFrame hn).horizon ≤ sourceTheta S.J 4 (scaleSequence S.J S.X) n := by
  rw [P.joinedFrame_horizon, P.restrictedFrame_horizon]
  exact P.source_stage.horizon_le_Theta

include hn in
/-- The inverse activation time is at most the previous shear, as in §5.4 (iii). -/
private theorem history_inverse_shear : P.time⁻¹ ≤ previousShear S.J S.X n := by
  rw [← one_div]
  exact (div_le_iff₀ (P.time_pos hn)).mpr (P.one_le_previousShear_mul_time hn)

/-- The bad-time cost of the joined step. -/
theorem joined_bad_cost :
    2*(gradientConstant*previousShear S.J S.X n)*(G).hchild*(G).badRatio ≤
      badCost S.J 4 gradientConstant gradientConstant hessianConstant 80
          (scaleSequence S.J S.X) n :=
  P.restrictedState.labels.joined_bad_pressure_cost_bound (P.joinedNormal hn)
      (P.joinedNormal_unit hn)
    R support compact P.restrictedLow P.time (P.time_pos hn) P.time_lt_nextHorizon
        (P.joinedFrame hn)
    G P.time⁻¹ P.time_le_one le_rfl S.J S.D S.stage_large S.X 4 gradientConstant gradientConstant
    hessianConstant 80 S.one_le_X (by norm_num) gradient_nonneg gradient_nonneg hessian_nonneg
        (by norm_num)
    S.normalForm.initial_shear S.normalForm.initial_frequency n
        (gradientConstant*previousShear S.J S.X n)
    (by rw [rpow_ofNat]; exact P.label_eq.le) (P.history_inverse_shear hn)
    (P.joinedGuards_CM hn hq hB).le
    (P.joinedGuards_CH hn hq hB).le (P.joined_horizon_bound hn)
    (by erw [P.joinedFrame_sigma]; exact P.normalized_sigma)
    (P.joinedGuards_shear hn hq hB).le le_rfl

/-- The initial increment cost of the joined step. -/
theorem joined_initial_cost :
    (G).hchild*(G).badRatio+(frequency S.J S.X n)^(-(1/4 : ℝ)) ≤ initialIncrement S.J S.X n := by
  have hb := P.joined_bad_cost hn hq hB
  have hm : 1 ≤ 2*(gradientConstant*previousShear S.J S.X n) := by
    have h := mul_le_mul_of_nonneg_left (S.one_le_previousShear n) gradient_nonneg
    nlinarith only [gradient_properties.1, h]
  have hn0 := mul_nonneg (G).child_nonneg (G).badRatio_nonneg
  have hh := mul_le_mul_of_nonneg_right hm hn0
  unfold initialIncrement
  nlinarith only [hb, hh]

/-- The pressure cost of the joined step. -/
theorem joined_pressure_cost :
    2*(gradientConstant*previousShear S.J S.X n)*(G).hchild*((G).δ*goodRatio+(G).badRatio)+
      (frequency S.J S.X n)^(-(1/4 : ℝ)) ≤ pressureIncrement S.J S.X n := by
  have h := P.restrictedState.labels.joined_upper_pressure_cost_bound
    (P.joinedNormal hn) (P.joinedNormal_unit hn) R support compact P.restrictedLow P.time
    (P.time_pos hn) P.time_lt_nextHorizon (P.joinedFrame hn) G P.time⁻¹ P.time_le_one le_rfl
    S.J S.D S.stage_large S.X 4 gradientConstant gradientConstant hessianConstant 80 S.one_le_X
    (by norm_num) gradient_nonneg gradient_nonneg hessian_nonneg (by norm_num)
    S.normalForm.initial_shear S.normalForm.initial_frequency n
        (gradientConstant*previousShear S.J S.X n)
    (by rw [rpow_ofNat]; exact P.label_eq.le) (P.history_inverse_shear hn)
    (P.joinedGuards_CM hn hq hB).le
    (P.joinedGuards_CH hn hq hB).le (P.joined_horizon_bound hn)
    (by erw [P.joinedFrame_sigma]; exact P.normalized_sigma)
    (P.joinedGuards_shear hn hq hB).le le_rfl (P.joinedGuards_delta hn hq hB).le
  unfold pressureIncrement initialIncrement
  exact (add_le_add h (le_refl ((frequency S.J S.X n)^(-(1/4 : ℝ))))).trans_eq
    (add_assoc _ _ _)

/-- The frame renewal errors of the joined step. -/
theorem joined_renewal_errors :
    (P.joinedGeometry hn hq hB).couplingError ≤ renewalCost S.J S.D 4 (q : ℝ) frameConstant S.X n ∧
    (P.joinedGeometry hn hq hB).tiltError ≤ renewalCost S.J S.D 4 (q : ℝ) frameConstant S.X n := by
  exact (G).renewal_errors_on_scales (by change (1/2 : ℝ) ≤ 1; norm_num)
    S.J S.D (by have h := S.stage_large; omega) 4 (q : ℝ) frameConstant S.X P.frame.a
    (by norm_num) frame_properties.1 S.one_le_X P.coupling_bounds.2 n (P.joinedFrame_a hn)
    ((P.joinedFrame_shear hn).trans P.frame_shear) (P.joined_horizon_bound hn)
    ((P.joinedFrame_G hn).le.trans P.frame_bound) ((P.joinedFrame_error hn).le.trans P.frame_error)
    (P.joined_source_neighbor hn hq hB) (P.joinedGuards_y hn hq hB)
    (by erw [P.joinedFrame_sigma]; exact P.tilt_upper)

end Joined

section Forward

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : Stage S 0)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

local notation "G" => P.forwardGuards hq hB

/-- The forward horizon is bounded by the source horizon. -/
private theorem forward_horizon_bound : P.forwardFrame.horizon ≤
    sourceTheta S.J 4 (scaleSequence S.J S.X) 0 := by
  rw [P.forwardFrame_horizon, P.restrictedFrame_horizon]
  exact P.source_stage.horizon_le_Theta

/-- The bad-time cost of the forward step. -/
theorem forward_bad_cost :
    2*(gradientConstant*previousShear S.J S.X 0)*(G).hchild*(G).earlyRatio ≤
      badCost S.J 4 gradientConstant gradientConstant hessianConstant 80
          (scaleSequence S.J S.X) 0 := by
  apply (G).bad_pressure_cost_bound S.J S.stage_large S.X 4 gradientConstant gradientConstant
    hessianConstant 80 S.one_le_X (by norm_num) gradient_nonneg gradient_nonneg hessian_nonneg
        (by norm_num)
    S.normalForm.initial_shear 0 (gradientConstant*previousShear S.J S.X 0) P.forward_horizon_bound
    _ le_rfl le_rfl
  rw [P.forwardFrame_sigma]
  exact P.normalized_sigma

/-- The initial increment cost of the forward step. -/
theorem forward_initial_cost :
    (G).hchild*(G).earlyRatio+(frequency S.J S.X 0)^(-(1/4 : ℝ)) ≤ initialIncrement S.J S.X 0 := by
  have hb := P.forward_bad_cost hq hB
  have hm : 1 ≤ 2*(gradientConstant*previousShear S.J S.X 0) := by
    have h := mul_le_mul_of_nonneg_left (S.one_le_previousShear 0) gradient_nonneg
    nlinarith only [gradient_properties.1, h]
  have hn0 := mul_nonneg (G).child_nonneg (G).earlyRatio_nonneg
  have hh := mul_le_mul_of_nonneg_right hm hn0
  unfold initialIncrement
  nlinarith only [hb, hh]

/-- The pressure cost of the forward step. -/
theorem forward_pressure_cost :
    2*(gradientConstant*previousShear S.J S.X 0)*(G).hchild*((G).δ*goodRatio+(G).earlyRatio)+
      (frequency S.J S.X 0)^(-(1/4 : ℝ)) ≤ pressureIncrement S.J S.X 0 := by
  have h := (G).upper_pressure_cost_bound S.J S.stage_large S.X 4 gradientConstant gradientConstant
    hessianConstant 80 S.one_le_X (by norm_num) gradient_nonneg gradient_nonneg hessian_nonneg
        (by norm_num)
    S.normalForm.initial_shear 0 (gradientConstant*previousShear S.J S.X 0) P.forward_horizon_bound
    (by rw [P.forwardFrame_sigma]; exact P.normalized_sigma) le_rfl le_rfl le_rfl
  unfold pressureIncrement initialIncrement
  linarith only [h]

/-- The frame renewal errors of the forward step. -/
theorem forward_renewal_errors :
    (P.forwardGeometry hq hB).couplingError ≤ renewalCost S.J S.D 4 (q : ℝ) frameConstant S.X 0 ∧
    (P.forwardGeometry hq hB).tiltError ≤ renewalCost S.J S.D 4 (q : ℝ) frameConstant S.X 0 := by
  exact (G).renewal_errors_on_scales (by change (1/2 : ℝ) ≤ 1; norm_num)
    S.J S.D (by have h := S.stage_large; omega) 4 (q : ℝ) frameConstant S.X P.frame.a
    (by norm_num) frame_properties.1 S.one_le_X P.coupling_bounds.2 0 P.forwardFrame_a
    (P.forwardFrame_shear.trans P.frame_shear) P.forward_horizon_bound
    (P.forwardFrame_G.le.trans P.frame_bound) (P.forwardFrame_error.le.trans P.frame_error)
    (P.forward_source_neighbor hq hB) rfl (by rw [P.forwardFrame_sigma]; exact P.tilt_upper)

end Forward
end EulerPacketInduction.Stage
