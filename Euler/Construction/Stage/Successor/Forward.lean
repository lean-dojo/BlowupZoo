/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Stage.Low.Propagation

public import Euler.Construction.Stage.Inputs
import Euler.Construction.Stage.Bounds.Estimates
import Euler.Construction.Stage.Bounds.PhysicalBounds
public import Euler.Construction.Stage.Transition.Core
import Euler.Construction.Parent.Geometry.Choice.Low
import Euler.Construction.Parent.Geometry.Choice.Renewal

/-!
# The time-zero stage transition

The normal step at time zero. One selected correction gives the next parent, its smooth state,
the low source bounds (5.4) and the renewed geometric frame. These form the child, envelope and
renewal of the stage transition, and hence the stage of index one.

## Main definitions

* `EulerPacketInduction.Stage.chooseForward`: the chosen forward correction.
* `EulerPacketInduction.Stage.forwardChild`: the child of the time-zero transition.
* `EulerPacketInduction.Stage.forwardRenewalWitness`: the renewal data of that child.
* `EulerPacketInduction.Stage.forwardNext`: the stage of index one.

## Main results

* `EulerPacketInduction.Stage.forwardRenewal_matches`: the renewed frame matches the geometry at
  the target time.
* `EulerPacketInduction.Stage.envelope_forwardChild`: the child satisfies the macroscopic envelope.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Finset Real InnerProductSpace Euler.ParentPacketFrames Euler.BaseDatum Euler.PacketSupport
  Euler.PacketSourceGeometry Euler.PacketInductionScales Euler.PacketLowConstants
  Euler.PacketSourceScaleSequence Euler.PacketGeometryLowBounds Euler.ParentNeighborThreshold

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : Stage S 0)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

local notation "I" => P.forwardInput hq hB
local notation "G" => P.forwardGuards hq hB
local notation "k" => frequency S.J S.X 0
local notation "hk" => S.normal_frequency 0
local notation "ell" => supportScale S.J S.X 1

/-- The geometric choice of the forward correction. -/
abbrev ForwardChoice :=
    GeometryForwardChoice I P.restrictedState k hk ell (S.support_pos 1) (S.supportScale_le_one 1)

/-- A chosen forward correction. -/
@[expose] def chooseForward : P.ForwardChoice hq hB := by
  have hsec := S.secondary_frequency 0 P.restrictedState.labels.K P.label_eq.le
  exact Classical.choice (exists_geometryForwardChoice I P.restrictedState k hk ell
    (S.support_pos 1) (S.supportScale_le_one 1) (P.forwardInput_frequency hq hB) hsec.1
    (by rw [P.forwardInput_scale]; exact hsec.2))

local notation "F" => P.chooseForward hq hB

/-- The next parent. -/
@[expose] def forwardParent : Parent := (F).parent

/-- The smooth state of the next parent. -/
@[expose] def forwardState : SmoothState (P.forwardParent hq hB) :=
  GeometryForwardChoice.state I P.restrictedState k hk ell (S.support_pos 1)
      (S.supportScale_le_one 1) F symmetric

/-- The renewed frame at the target time. -/
def forwardRenewal : ParentFrame (frameData (P.forwardParent hq hB))
    (P.forwardGeometry hq hB).targetTime :=
  (F).renewal symmetric (gradientConstant*previousShear S.J S.X 0)
    (hessianConstant*previousShear S.J S.X 0*olderShear S.J S.X 0)
    (frameConstant*(1+previousShear S.J S.X 0))
    (mul_nonneg gradient_nonneg (zero_le_one.trans (S.one_le_previousShear 0)))
    (next_frame_bounds (S := S) (n := 0)).1 (next_frame_bounds (S := S) (n := 0)).2.1
    (next_frame_bounds (S := S) (n := 0)).2.2
    P.restricted_gradient_bound P.restricted_hessian_bound
    firstNormal firstNormal_unit firstFrame support compact

/-- The renewed frame matches the geometry at the target. -/
theorem forwardRenewal_matches :
    RenewalAtTarget (P.forwardGeometry hq hB) (P.forwardRenewal hq hB) :=
  (F).renewal_matches symmetric (gradientConstant*previousShear S.J S.X 0)
    (hessianConstant*previousShear S.J S.X 0*olderShear S.J S.X 0)
    (frameConstant*(1+previousShear S.J S.X 0))
    (mul_nonneg gradient_nonneg (zero_le_one.trans (S.one_le_previousShear 0)))
    (next_frame_bounds (S := S) (n := 0)).1 (next_frame_bounds (S := S) (n := 0)).2.1
    (next_frame_bounds (S := S) (n := 0)).2.2
    P.restricted_gradient_bound P.restricted_hessian_bound
    firstNormal firstNormal_unit firstFrame support compact

/-- The child of the time-zero transition. -/
@[expose] def forwardChild :
    StageTransition.Child P where
  parent := P.forwardParent hq hB
  state := P.forwardState hq hB
  horizon_eq := rfl
  scale_eq := rfl
  label_eq := by
    simpa only [forwardState, previousFrequency] using
      GeometryForwardChoice.state_label_constant
        I P.restrictedState k hk ell (S.support_pos 1) (S.supportScale_le_one 1) F symmetric

/-- The physical envelope of the forward child. -/
theorem envelope_forwardChild :
    StageTransition.Envelope P (P.forwardChild hq hB) := by
  let CM := gradientConstant * previousShear S.J S.X 0
  let CH :=
    hessianConstant *
      previousShear S.J S.X 0 *
      olderShear S.J S.X 0
  refine {
    gradient := ?_
    hessian := ?_
    initial := ?_
    pressure := ?_
  }
  · intro t x
    have h :=
      ((F).physical_bounds symmetric CM CH
        P.restricted_gradient_bound
        P.restricted_hessian_bound t x).1
    have hc := P.forward_initial_cost hq hB
    change ‖fderiv ℝ
      (fun y ↦ (P.forwardChild hq hB).state.evolution.velocity (t, y)) x‖ ≤ _ at h
    rw [P.forwardInput_geometry] at h
    rw [P.forwardGuards_shear] at h hc
    dsimp [CM] at h
    calc
      _ ≤ gradientConstant * previousShear S.J S.X 0 +
          shear S.J S.X 0 * (goodRatio + (P.forwardGuards hq hB).earlyRatio) +
          frequency S.J S.X 0 ^ (-(1 / 4 : ℝ)) := h
      _ = gradientConstant * previousShear S.J S.X 0 +
          shear S.J S.X 0 * goodRatio +
          (shear S.J S.X 0 * (P.forwardGuards hq hB).earlyRatio +
            frequency S.J S.X 0 ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := by linarith
  · intro t x
    have h :=
      ((F).physical_bounds symmetric CM CH
        P.restricted_gradient_bound
        P.restricted_hessian_bound t x).2.1
    have hc := P.forward_bad_cost hq hB
    change ‖fderiv ℝ ((P.forwardChild hq hB).state.evolution.force t) x‖ ≤ _ at h
    rw [P.forwardInput_geometry] at h
    rw [P.forwardGuards_shear] at h hc
    dsimp [CM, CH] at h
    unfold initialIncrement
    calc
      _ ≤ hessianConstant * previousShear S.J S.X 0 * olderShear S.J S.X 0 +
          2 * (gradientConstant * previousShear S.J S.X 0) *
            shear S.J S.X 0 * (goodRatio + (P.forwardGuards hq hB).earlyRatio) +
          frequency S.J S.X 0 ^ (-(1 / 4 : ℝ)) := h
      _ = hessianConstant * previousShear S.J S.X 0 * olderShear S.J S.X 0 +
          2 * (gradientConstant * previousShear S.J S.X 0) *
            shear S.J S.X 0 * goodRatio +
          (2 * (gradientConstant * previousShear S.J S.X 0) *
            shear S.J S.X 0 * (P.forwardGuards hq hB).earlyRatio +
            frequency S.J S.X 0 ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := by linarith
  · intro x
    have h := (F).initial_gradient_bound symmetric x
    exact h.trans (P.forward_initial_cost hq hB)
  · intro t x z
    have h :=
      ((F).physical_bounds symmetric CM CH
        P.restricted_gradient_bound
        P.restricted_hessian_bound t x).2.2 z
    have hc := P.forward_pressure_cost hq hB
    rw [P.forwardInput_low, P.forwardInput_geometry] at h
    rw [P.forwardGuards_shear, P.forwardGuards_delta] at h hc
    dsimp [CM] at h
    have hscalar :
        P.low.K +
            2 * (gradientConstant * previousShear S.J S.X 0) * shear S.J S.X 0 *
              (spike S.J S.X 0 * goodRatio + (P.forwardGuards hq hB).earlyRatio) +
            frequency S.J S.X 0 ^ (-(1 / 4 : ℝ)) ≤
          P.low.K + pressureIncrement S.J S.X 0 := by linarith
    apply h.trans
    rw [P.restrictedLow_pressure]
    exact mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖z‖)

/-- The renewal data of the forward child. -/
def forwardRenewalWitness :
    StageTransition.Renewal
      P
      (P.forwardChild hq hB)
      {x : ℝ^3 // ‖x‖ ≤ (1/2 : ℝ)} where
  geometry := P.forwardGeometry hq hB
  frame := P.forwardRenewal hq hB
  target_match := P.forwardRenewal_matches hq hB

  targetTime_eq :=
    P.forwardGeometry_targetTime hq hB

  delta_pos := by
    change 0 < (G).δ
    exact (I).delta_pos

  oldCoupling_eq := by
    change P.forwardFrame.a = P.frame.a
    exact P.forwardFrame_a

  childShear_eq := by rfl

  couplingError_le :=
    (P.forward_renewal_errors hq hB).1

  tiltError_le :=
    (P.forward_renewal_errors hq hB).2

  y_eq := by rfl

  frame_bound := by rfl

  frame_error := by rfl

/-- The stage of index one. -/
@[expose] def forwardNext : Stage S 1 :=
  StageTransition.nextStage
    P
    (P.forwardChild hq hB)
    (P.envelope_forwardChild hq hB)
    (P.forwardRenewalWitness hq hB)

/-- The stage of index one sits at the next time. -/
theorem forwardNext_time : (P.forwardNext hq hB).time=P.nextTime := by rfl

end EulerPacketInduction.Stage
