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
public import Euler.Construction.Parent.Geometry.Choice.Low
import Euler.Construction.Parent.Geometry.Choice.Renewal
import Euler.Construction.Parent.Geometry.Choice.Initial

/-!
# The positive-history successor stage

In the induction of §5 each stage builds the next Euler solution from the current one. Here the
next activation time is positive, so the step uses the joined packet. One correction builds the
next state, its localized low bounds, the renewed frame and the exact initial increment of (3.60).
No premise about a later stage is used.

## Main definitions

* `chooseJoined`: the joined geometry of this stage.
* `joinedChild`: the child stage built by the joined step.
* `joinedNext`: the next stage.

## Main results

* `joinedRenewal_matches`: the renewed frame matches the target geometry.
* `joinedEnvelope`: the child satisfies the stage envelope.
* `joinedNext_initial_velocity`: the initial velocity of the next stage is the current one plus the
  joined packet.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15 to 17.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Finset Real InnerProductSpace Euler.ParentPacketFrames Euler.BaseDatum Euler.PacketSupport
  Euler.PacketSourceGeometry Euler.PacketInductionScales Euler.PacketLowConstants
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketGeometryLowBounds
  Euler.ParentNeighborThreshold

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} {n : ℕ} (P : Stage S n)
  (hn : n ≠ 0) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

local notation "I" => P.joinedInput hn hq hB
local notation "G" => P.joinedGuards hn hq hB
local notation "k" => frequency S.J S.X n
local notation "hk" => S.normal_frequency n
local notation "ell" => supportScale S.J S.X (n+1)

/-- The joined geometry choice at this stage. -/
abbrev JoinedChoice :=
  GeometryJoinedChoice I P.restrictedState k hk ell (S.support_pos (n+1))
      (S.supportScale_le_one (n+1))

/-- A joined geometry choice, picked from `exists_geometryJoinedChoice`. -/
@[expose] def chooseJoined : P.JoinedChoice hn hq hB := by
  have hsec := S.secondary_frequency n P.restrictedState.labels.K P.label_eq.le
  exact Classical.choice (exists_geometryJoinedChoice I P.restrictedState k hk ell
    (S.support_pos (n+1)) (S.supportScale_le_one (n+1)) (P.joinedInput_frequency hn hq hB) hsec.1
    (by rw [P.joinedInput_scale hn hq hB]; exact hsec.2))

local notation "F" => P.chooseJoined hn hq hB

/-- The parent of the next stage. -/
@[expose] def joinedParent : Parent := (F).parent

/-- The smooth state of the next stage. -/
@[expose] def joinedState : SmoothState (P.joinedParent hn hq hB) :=
  GeometryJoinedChoice.state I P.restrictedState k hk ell
    (S.support_pos (n+1)) (S.supportScale_le_one (n+1)) F symmetric

/-- The renewed frame of the next stage. -/
def joinedRenewal : ParentFrame (frameData (P.joinedParent hn hq hB))
    (P.joinedGeometry hn hq hB).targetTime :=
  (F).renewal symmetric (gradientConstant*previousShear S.J S.X n)
    (hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n)
    (frameConstant*(1+previousShear S.J S.X n))
    (mul_nonneg gradient_nonneg (zero_le_one.trans (S.one_le_previousShear n)))
    (next_frame_bounds (S := S) (n := n)).1 (next_frame_bounds (S := S) (n := n)).2.1
    (next_frame_bounds (S := S) (n := n)).2.2
    P.restricted_gradient_bound P.restricted_hessian_bound
    firstNormal firstNormal_unit firstFrame support compact

/-- The renewal matches the target geometry. -/
theorem joinedRenewal_matches :
    RenewalAtTarget (P.joinedGeometry hn hq hB) (P.joinedRenewal hn hq hB) :=
  (F).renewal_matches symmetric (gradientConstant*previousShear S.J S.X n)
    (hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n)
    (frameConstant*(1+previousShear S.J S.X n))
    (mul_nonneg gradient_nonneg (zero_le_one.trans (S.one_le_previousShear n)))
    (next_frame_bounds (S := S) (n := n)).1 (next_frame_bounds (S := S) (n := n)).2.1
    (next_frame_bounds (S := S) (n := n)).2.2
    P.restricted_gradient_bound P.restricted_hessian_bound
    firstNormal firstNormal_unit firstFrame support compact

/-- The child stage built by the joined step. -/
@[expose] def joinedChild :
    StageTransition.Child P where
  parent := P.joinedParent hn hq hB
  state := P.joinedState hn hq hB
  horizon_eq := rfl
  scale_eq := rfl
  label_eq := by
    simpa only [joinedState, previousFrequency] using
      GeometryJoinedChoice.state_label_constant
        I P.restrictedState k hk ell (S.support_pos (n + 1))
            (S.supportScale_le_one (n + 1)) F symmetric

/-- The child satisfies the stage envelope: the bounds on its velocity gradient, force gradient,
initial increment and pressure. -/
theorem joinedEnvelope :
    StageTransition.Envelope P (P.joinedChild hn hq hB) := by
  let CM := gradientConstant * previousShear S.J S.X n
  let CH :=
    hessianConstant *
      previousShear S.J S.X n *
      olderShear S.J S.X n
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
    have hc := P.joined_initial_cost hn hq hB
    change ‖fderiv ℝ
      (fun y ↦ (P.joinedChild hn hq hB).state.evolution.velocity (t, y)) x‖ ≤ _ at h
    rw [P.joinedInput_geometry] at h
    rw [P.joinedGuards_shear] at h hc
    dsimp [CM] at h
    calc
      _ ≤ gradientConstant * previousShear S.J S.X n +
          shear S.J S.X n * (goodRatio + (P.joinedGuards hn hq hB).badRatio) +
          frequency S.J S.X n ^ (-(1 / 4 : ℝ)) := h
      _ = gradientConstant * previousShear S.J S.X n +
          shear S.J S.X n * goodRatio +
          (shear S.J S.X n * (P.joinedGuards hn hq hB).badRatio +
            frequency S.J S.X n ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := by linarith
  · intro t x
    have h :=
      ((F).physical_bounds symmetric CM CH
        P.restricted_gradient_bound
        P.restricted_hessian_bound t x).2.1
    have hc := P.joined_bad_cost hn hq hB
    change ‖fderiv ℝ ((P.joinedChild hn hq hB).state.evolution.force t) x‖ ≤ _ at h
    rw [P.joinedInput_geometry] at h
    rw [P.joinedGuards_shear] at h hc
    dsimp [CM, CH] at h
    unfold initialIncrement
    calc
      _ ≤ hessianConstant * previousShear S.J S.X n * olderShear S.J S.X n +
          2 * (gradientConstant * previousShear S.J S.X n) *
            shear S.J S.X n * (goodRatio + (P.joinedGuards hn hq hB).badRatio) +
          frequency S.J S.X n ^ (-(1 / 4 : ℝ)) := h
      _ = hessianConstant * previousShear S.J S.X n * olderShear S.J S.X n +
          2 * (gradientConstant * previousShear S.J S.X n) *
            shear S.J S.X n * goodRatio +
          (2 * (gradientConstant * previousShear S.J S.X n) *
            shear S.J S.X n * (P.joinedGuards hn hq hB).badRatio +
            frequency S.J S.X n ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := by linarith
  · intro x
    have h := (F).initial_gradient_bound symmetric x
    exact h.trans
      (P.joined_initial_cost hn hq hB)
  · intro t x z
    have h :=
      ((F).physical_bounds symmetric CM CH
        P.restricted_gradient_bound
        P.restricted_hessian_bound t x).2.2 z
    have hc := P.joined_pressure_cost hn hq hB
    simp only [P.joinedInput_low, P.joinedInput_geometry] at h
    rw [P.joinedGuards_shear, P.joinedGuards_delta] at h hc
    dsimp [CM] at h
    have hscalar :
        P.low.K +
            2 * (gradientConstant * previousShear S.J S.X n) * shear S.J S.X n *
              (spike S.J S.X n * goodRatio + (P.joinedGuards hn hq hB).badRatio) +
            frequency S.J S.X n ^ (-(1 / 4 : ℝ)) ≤
          P.low.K + pressureIncrement S.J S.X n := by linarith
    apply h.trans
    rw [P.restrictedLow_pressure]
    exact mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖z‖)

/-- The renewal witness of the child. -/
def joinedRenewalWitness :
    StageTransition.Renewal
      P
      (P.joinedChild hn hq hB)
      {x : ℝ^3 // ‖x‖ ≤ (1/2 : ℝ)} where
  geometry := P.joinedGeometry hn hq hB
  frame := P.joinedRenewal hn hq hB
  target_match := P.joinedRenewal_matches hn hq hB

  targetTime_eq :=
    P.joinedGeometry_targetTime hn hq hB

  delta_pos := by
    change 0 < (G).δ
    exact (I).delta_pos

  oldCoupling_eq := by
    change (P.joinedFrame hn).a = P.frame.a
    exact P.joinedFrame_a hn

  childShear_eq := by
    change (G).hchild =
      previousShear S.J S.X (n + 1)
    simpa only [previousShear] using
      P.joinedGuards_shear hn hq hB

  couplingError_le :=
    (P.joined_renewal_errors hn hq hB).1

  tiltError_le :=
    (P.joined_renewal_errors hn hq hB).2

  y_eq := by
    change (G).y =
      (scaleSequence S.J S.X (n + 1))⁻¹
    exact P.joinedGuards_y hn hq hB

  frame_bound := by
    exact le_rfl

  frame_error := by
    exact le_rfl

/-- The next stage, built from the joined child, its envelope and its renewal witness. -/
@[expose] def joinedNext : Stage S (n + 1) :=
  StageTransition.nextStage
    P
    (P.joinedChild hn hq hB)
    (P.joinedEnvelope hn hq hB)
    (P.joinedRenewalWitness hn hq hB)

/-- The next stage starts at the next time. -/
theorem joinedNext_time : (P.joinedNext hn hq hB).time=P.nextTime := by rfl

/-- At time zero the velocity of the next stage is the current velocity plus the high and mean
parts of the joined packet at frequency `k`. -/
theorem joinedNext_initial_velocity :
    (fun x ↦ (P.joinedNext hn hq hB).state.evolution.velocity (0, x)) =
      (fun x ↦ P.state.evolution.velocity (0, x))+((I).high k+(I).mean k) :=
  GeometryJoinedChoice.state_velocity_initial I P.restrictedState k hk ell
    (S.support_pos (n+1)) (S.supportScale_le_one (n+1)) F symmetric

end EulerPacketInduction.Stage
