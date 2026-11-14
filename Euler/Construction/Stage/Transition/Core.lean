/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry
import Euler.Construction.Stage.Low.Propagation
import Euler.Construction.Parent.Evolution.LowBounds
import Euler.Construction.Parent.Renewal.Parameters
import Euler.Construction.Stage.Low.BoundPropagation

/-
Authors: Yuren Tang
ORCID: https://orcid.org/0009-0006-0847-3330
Introduced: 2026
-/

/-!
# The packet stage transition

The zero-history and positive-history constructions of the next packet have different suppliers,
but they propagate the stage invariant `Stage` from `n` to `n + 1` in the same way. A supplier
produces one child flow together with two statements about that child: a macroscopic envelope
bounding its gradient, Hessian, initial data and pressure, and a renewal certificate for its
frame at the next target time. The low-order bounds of the child are rebuilt from the envelope.

## Main definitions

* `StageTransition.Child`: the child flow with its horizon, support scale and label count.
* `StageTransition.Envelope`: the gradient, Hessian, initial-data and pressure bounds of the child.
* `StageTransition.nextLow`: the low-order bounds of the child, rebuilt from the envelope.
* `StageTransition.Renewal`: the renewed frame of the child at the next target time.
* `StageTransition.nextStage`: the stage `n + 1` built from a child, envelope and renewal.

## Main results

* `StageTransition.Renewal.coupling_tilt_bounds`: the renewal keeps the coupling error within the
  renewal cost and the normalized tilt in `[1/2, 2]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 17.1 and 17.2.
-/
public section

noncomputable section

namespace EulerPacketInduction

open Set Finset Real InnerProductSpace Euler.ParentPacketFrames Euler.PacketSourceGeometry
  Euler.PacketMovingFrame Euler.PacketLowConstants Euler.PacketInductionScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm
  Euler.ParentRenewalScale Euler.PacketGeometryLowBounds

namespace StageTransition

variable {c B : ℝ} {S : Scales c B} {n : ℕ}

/-- The child of one packet transition, with the coherences needed by the next stage. -/
structure Child (P : Stage S n) where
  /-- The child flow. -/
  parent : Parent
  /-- The smooth Euler state of the child flow. -/
  state : SmoothState parent
  /-- The child lifespan is the next horizon selected by the parent stage. -/
  horizon_eq : parent.T = P.nextHorizon
  /-- The child localization scale is supportScale at stage n+1. -/
  scale_eq : parent.ell = supportScale S.J S.X (n + 1)
  /-- The child label constant is the previous frequency at stage n+1 raised to the power 80. -/
  label_eq :
    state.labels.K = (previousFrequency S.J S.D S.X (n + 1)) ^ 80

/-- The macroscopic physical envelope of a child. -/
structure Envelope (P : Stage S n) (C : Child P) : Prop where
  /-- The child velocity gradient is bounded by gradientConstant*previousShear, the current
  shear times goodRatio and the initial increment, uniformly on its closed lifespan. -/
  gradient :
    ∀ (t : Icc (0 : ℝ) C.parent.T) (x : ℝ^3),
      ‖fderiv ℝ (fun y ↦ C.state.evolution.velocity (t, y)) x‖ ≤
        gradientConstant * previousShear S.J S.X n +
          shear S.J S.X n * goodRatio +
          initialIncrement S.J S.X n

  /-- The child pressure Hessian is bounded by the previous/older shear product, the mixed
  current-shear term and the initial increment, uniformly in space and time. -/
  hessian :
    ∀ (t : Icc (0 : ℝ) C.parent.T) (x : ℝ^3),
      ‖fderiv ℝ (C.state.evolution.force t) x‖ ≤
        hessianConstant * previousShear S.J S.X n *
            olderShear S.J S.X n +
          2 * (gradientConstant * previousShear S.J S.X n) *
            shear S.J S.X n * goodRatio +
          initialIncrement S.J S.X n

  /-- At time zero, the child velocity gradient differs from the restricted parent gradient by
  at most initialIncrement. -/
  initial :
    ∀ x : ℝ^3,
      ‖fderiv ℝ (fun y ↦ C.state.evolution.velocity (0, y)) x -
          fderiv ℝ
            (fun y ↦ P.restrictedState.evolution.velocity (0, y)) x‖ ≤
        initialIncrement S.J S.X n

  /-- The child pressure Hessian quadratic form is bounded above by (restrictedLow.K +
  pressureIncrement) times the squared vector norm. -/
  pressure :
    ∀ (t : Icc (0 : ℝ) C.parent.T) (x z : ℝ^3),
      ⟪fderiv ℝ (C.state.evolution.force t) x z, z⟫_ℝ ≤
        (P.restrictedLow.K + pressureIncrement S.J S.X n) * ‖z‖ ^ 2

/-- The low-order bounds of the child, rebuilt from the envelope. -/
def nextLow (P : Stage S n) (C : Child P) (E : Envelope P C) :
    LowBounds C.parent := by
  have hi0 : 0 ≤ initialIncrement S.J S.X n :=
    S.initial_series.nonneg n
  have hp0 : 0 ≤ pressureIncrement S.J S.X n :=
    S.pressure_series.nonneg n
  refine P.restrictedState.evolution.updateLowBounds C.state.evolution P.restrictedLow
    (initialIncrement S.J S.X n) (P.restrictedLow.K + pressureIncrement S.J S.X n)
    hi0 (add_nonneg P.restrictedLow.K_nonneg hp0) E.initial E.pressure ?_
  -- Localization depends only on the common horizon and the two summable increments.
  rw [C.horizon_eq]
  simpa only [P.restrictedLow_pressure, P.restrictedLow_exterior,
    P.restrictedLow_core, P.restrictedLow_radius] using
    P.next_localized P.nextHorizon (initialIncrement S.J S.X n)
      (pressureIncrement S.J S.X n) P.nextHorizon_pos.le P.nextHorizon_le_base
      hi0 hp0 le_rfl le_rfl

/-- Renewal data for the same child. The geometry index is arbitrary, since the transition does not
depend on the indexing type of either supplier. -/
structure Renewal (P : Stage S n) (C : Child P) (ι : Type) where
  /-- The physical geometry of the renewal: target time, width, coupling and child shear. -/
  geometry : PhysicalGeometryData ι
  /-- The frame of the child activated at the target time of the geometry. -/
  frame :
    ParentFrame (frameData C.parent) geometry.targetTime

  /-- The renewed frame matches the physical geometry matrix, rays and coupling at the target. -/
  target_match :
    RenewalAtTarget geometry frame

  /-- The physical geometry target time is the parent stage nextTime. -/
  targetTime_eq :
    geometry.targetTime = P.nextTime

  /-- The renewal geometry width δ is strictly positive. -/
  delta_pos :
    0 < geometry.δ

  /-- The renewal old coupling equals the parent frame coupling. -/
  oldCoupling_eq :
    geometry.a = P.frame.a

  /-- The renewal child shear equals previousShear at stage n+1. -/
  childShear_eq :
    geometry.hchild = previousShear S.J S.X (n + 1)

  /-- The renewal coupling error is at most the stage renewalCost with fixed exponent four. -/
  couplingError_le :
    geometry.couplingError ≤
      renewalCost S.J S.D 4 c frameConstant S.X n

  /-- The renewal tilt error is at most the same stage renewalCost with exponent four. -/
  tiltError_le :
    geometry.tiltError ≤
      renewalCost S.J S.D 4 c frameConstant S.X n

  /-- The reciprocal target parameter is the inverse of scaleSequence at stage n+1. -/
  y_eq :
    geometry.y = (scaleSequence S.J S.X (n + 1))⁻¹

  /-- The renewed frame size is at most frameConstant times one plus the stage-(n+1) older
  shear. -/
  frame_bound :
    frame.G ≤
      frameConstant * (1 + olderShear S.J S.X (n + 1))

  /-- The renewed frame error is at most priorError at stage n+1. -/
  frame_error :
    frame.error ≤ priorError S.J S.D S.X (n + 1)

namespace Renewal

variable {ι : Type}

/-- The renewed frame at the next time. -/
def nextFrame
    (P : Stage S n) (C : Child P) (R : Renewal P C ι) :
    ParentFrame (frameData C.parent) P.nextTime :=
  R.frame.changeActivation R.targetTime_eq

/-- The renewal keeps the coupling and tilt within the renewal cost. -/
theorem coupling_tilt_bounds
    (P : Stage S n) (C : Child P) (R : Renewal P C ι) :
    |R.frame.a / P.frame.a - 1| ≤
        renewalCost S.J S.D 4 c frameConstant S.X n ∧
      (1 / 2 ≤
          R.frame.sigma ^ 2 *
            (scaleSequence S.J S.X (n + 1)) ^ 2 ∧
        R.frame.sigma ^ 2 *
            (scaleSequence S.J S.X (n + 1)) ^ 2 ≤ 2) := by
  have htilt_small : R.geometry.tiltError ≤ (1 / 2 : ℝ) :=
    R.tiltError_le.trans
      ((S.renewal_series.term_le n).trans (by norm_num))
  have htilt := R.target_match.tilt_interval htilt_small
  have hcoupling :=
    R.target_match.coupling_error.trans R.couplingError_le
  rw [R.oldCoupling_eq] at hcoupling
  rw [R.y_eq, inv_inv] at htilt
  refine ⟨hcoupling, ?_⟩
  constructor
  · nlinarith [htilt.1]
  · nlinarith [htilt.2]

end Renewal

/-- The stage `n + 1` built from a child, its envelope and its renewal. -/
@[expose] def nextStage
    {ι : Type}
    (P : Stage S n)
    (C : Child P)
    (E : Envelope P C)
    (R : Renewal P C ι) :
    Stage S (n + 1) := by
  have hi : initialIncrement S.J S.X n ≤ 1 :=
    (S.initial_series.term_le n).trans (by linarith only [S.delta_small])
  -- Scale separation absorbs the packet's gradient and Hessian into the next stage bounds.
  have hgrad :
      gradientConstant * previousShear S.J S.X n +
          shear S.J S.X n * (goodRatio + 0) + initialIncrement S.J S.X n ≤
        gradientConstant * shear S.J S.X n := (by
    exact Euler.PacketLowBoundPropagation.gradient_bound
      gradientConstant
      (previousShear S.J S.X n)
      (shear S.J S.X n)
      goodRatio
      0
      (initialIncrement S.J S.X n)
      gradient_properties.1
      (S.one_le_previousShear n)
      (S.one_le_shear n)
      (S.shear_separation n)
      gradient_properties.2.2
      (by simpa using hi))
  have hhess :
      hessianConstant * previousShear S.J S.X n * olderShear S.J S.X n +
          2 * gradientConstant * previousShear S.J S.X n * shear S.J S.X n *
            (goodRatio + 0) + initialIncrement S.J S.X n ≤
        hessianConstant * shear S.J S.X n * previousShear S.J S.X n := (by
    exact Euler.PacketLowBoundPropagation.hessian_bound
      gradientConstant
      hessianConstant
      (previousShear S.J S.X n)
      (olderShear S.J S.X n)
      (shear S.J S.X n)
      goodRatio
      0
      (initialIncrement S.J S.X n)
      hessian_properties.1
      (S.one_le_previousShear n)
      (S.one_le_shear n)
      (S.olderShear_le n)
      (S.shear_separation n)
      hessian_properties.2.2
      (by simpa using hi))
  have hparams := R.coupling_tilt_bounds P C
  refine {
    parent := C.parent
    state := C.state
    low := nextLow P C E
    time := P.nextTime
    time_nonneg := P.nextTime_pos.le
    time_zero := fun h ↦ by omega
    time_lower := fun _ ↦ P.nextTime_lower
    horizon_eq := by
      simpa [Stage.nextHorizon] using C.horizon_eq
    horizon_le := by
      exact C.horizon_eq.le.trans P.nextHorizon_le_base
    scale_eq := C.scale_eq
    label_eq := C.label_eq
    gradient_bound := by
      intro t x
      change _ ≤ gradientConstant * shear S.J S.X n
      exact (E.gradient t x).trans (by simpa only [add_zero] using hgrad)
    hessian_bound := by
      intro t x
      change _ ≤ hessianConstant * shear S.J S.X n * previousShear S.J S.X n
      exact (E.hessian t x).trans (by simpa only [add_zero, mul_assoc] using hhess)
    exterior_bound := by
      change P.restrictedLow.Be + initialIncrement S.J S.X n ≤ _
      rw [P.restrictedLow_exterior]
      exact (P.initial_bound_succ _ le_rfl).1
    core_bound := by
      change P.restrictedLow.Bc + initialIncrement S.J S.X n ≤ _
      rw [P.restrictedLow_core]
      exact (P.initial_bound_succ _ le_rfl).2
    pressure_bound := by
      change P.restrictedLow.K + pressureIncrement S.J S.X n ≤ _
      rw [P.restrictedLow_pressure]
      exact P.pressure_bound_succ _ le_rfl
    boundary_eq := by rfl
    radius_eq := by
      exact P.restrictedLow_radius.trans P.radius_eq
    frame := R.nextFrame P C
    frame_shear := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_shear
      ] using
        (R.target_match.shear_eq R.delta_pos).trans R.childShear_eq
    frame_bound := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_G
      ] using R.frame_bound
    frame_error := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_error
      ] using R.frame_error
    coupling_error := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_a
      ] using
        P.coupling_error_succ R.frame.a hparams.1
    tilt_lower := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_sigma
      ] using hparams.2.1
    tilt_upper := by
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_sigma
      ] using hparams.2.2
    compression := by
      intro _
      have hc :=
        R.target_match.background_compression_of_error_le_one
          (priorError S.J S.D S.X (n + 1))
          (S.priorError_le_one (n + 1))
      simpa only [
        Renewal.nextFrame,
        ParentFrame.changeActivation_B,
        ParentFrame.changeActivation_m,
        ← R.targetTime_eq
      ] using hc
  }

/-- The parent of the next stage is the parent of the child. -/
@[simp] theorem nextStage_parent
    {ι : Type}
    (P : Stage S n) (C : Child P)
    (E : Envelope P C) (R : Renewal P C ι) :
    (nextStage P C E R).parent = C.parent := by rfl

/-- The Euler state of the next stage is the state of the child. -/
@[simp] theorem nextStage_state
    {ι : Type}
    (P : Stage S n) (C : Child P)
    (E : Envelope P C) (R : Renewal P C ι) :
    (nextStage P C E R).state = C.state := by rfl

/-- The activation time of the next stage is the next time of the stage. -/
@[simp] theorem nextStage_time
    {ι : Type}
    (P : Stage S n) (C : Child P)
    (E : Envelope P C) (R : Renewal P C ι) :
    (nextStage P C E R).time = P.nextTime := by rfl

end StageTransition
end EulerPacketInduction
