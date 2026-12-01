/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.Choice.Center
import Euler.Construction.Parent.Budgets.Packet.InitialLowBounds

/-!
# Low bounds for the child of a packet choice

The correction selected by a forward or joined packet choice controls the child state on the whole
time horizon. `physical_bounds` bounds the child velocity gradient by
`CM + h (goodRatio + r) + k^(-1/4)`, the gradient of the force by the same expression with a factor
`2 CM`, and the quadratic form of the force gradient from above; here `h` is the child scale and `r`
is `earlyRatio` on the forward branch and `badRatio` on the joined branch. `initial_gradient_bound`
bounds the jump of the velocity gradient at time zero by `h r + k^(-1/4)`, which is the source guard
for the next stage. Together they carry the low bounds (5.4) and (5.5) of §5.4 of the paper to the
child.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

open Set InnerProductSpace Euler.PacketSourceGeometry Euler.PacketSourceFrequency
  Euler.PacketGeometryLowBounds
open scoped Gradient

namespace Euler.ParentPacketFrames.Evolution

/-- A bound on the pressure Hessian of an evolution at `(t, x)` and an upper bound on the quadratic
form of that Hessian are the same bounds for the derivative of the force. -/
private theorem force_bounds_of_pressure_hessian {A : Parent} (E : Evolution A)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) {b c : ℝ}
    (h : ‖fderiv ℝ (∇ (fun y ↦ E.pressure (t, y))) x‖ ≤ b ∧
      ∀ z, ⟪fderiv ℝ (∇ (fun y ↦ E.pressure (t, y))) x z, z⟫_ℝ ≤ c * ‖z‖ ^ 2) :
    ‖fderiv ℝ (E.force t) x‖ ≤ b ∧ ∀ z, ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ c * ‖z‖ ^ 2 := by
  rw [← E.pressure_hessian_eq_force]
  exact h

end Euler.ParentPacketFrames.Evolution

namespace Euler.ParentPacketFrames.GeometryForwardChoice

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {I : GeometryForwardInput U} {S : SmoothState I.parent}
  {k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)

/-- Whole-horizon bounds on the velocity gradient, the force gradient and the force quadratic
form of the child of a forward choice. -/
theorem physical_bounds
    (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
    (CM CH : ℝ)
    (hCM : ∀ (t : Icc (0 : ℝ) I.parent.T) x,
      ‖fderiv ℝ (fun y ↦ S.evolution.velocity (t, y)) x‖ ≤ CM)
    (hCH : ∀ (t : Icc (0 : ℝ) I.parent.T) x,
      ‖fderiv ℝ (S.evolution.force t) x‖ ≤ CH)
    (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦
          (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity
            (t,y)) x‖ ≤
      CM + I.geometry.hchild *
        (goodRatio + I.geometry.earlyRatio) +
        k^(-(1/4 : ℝ)) ∧
    ‖fderiv ℝ
        ((state I S k hk nextEll hnext hnext1 F hSym).evolution.force t)
        x‖ ≤
      CH + 2*CM*I.geometry.hchild *
        (goodRatio + I.geometry.earlyRatio) +
        k^(-(1/4 : ℝ)) ∧
    ∀ z : ℝ^3,
      ⟪fderiv ℝ
          ((state I S k hk nextEll hnext hnext1 F hSym).evolution.force t)
          x z, z⟫_ℝ ≤
        (I.low.K +
          2*CM*I.geometry.hchild *
            (I.geometry.δ*goodRatio + I.geometry.earlyRatio) +
          k^(-(1/4 : ℝ))) * ‖z‖^2 := by
  have h :=
    S.evolution.exactForwardPacket_whole_horizon_low_bounds
      I.normal I.normal_unit I.coordinates
      I.support I.support_compact
      F.Q (residual I S k hk nextEll hnext hnext1 F) k (mul_inv_cancel₀ hk.pos.ne')
      I.geometry I.halfBall I.delta_pos I.delta_le_one
      (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))
      CM CH I.low.K F.errors
      hCM hCH
      (S.evolution.force_quadratic_upper_of_lowBounds I.low)
      t x
  exact ⟨h.1, Evolution.force_bounds_of_pressure_hessian
    (state I S k hk nextEll hnext hnext1 F hSym).evolution t x h.2⟩

/-- At time zero the child velocity gradient of a forward choice differs from the old one by at
most `hchild * earlyRatio + k^(-1/4)`. -/
theorem initial_gradient_bound
    (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
    (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦
          (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity
            (0,y)) x -
      fderiv ℝ (fun y ↦ S.evolution.velocity (0,y)) x‖ ≤
        I.geometry.hchild * I.geometry.earlyRatio +
          k^(-(1/4 : ℝ)) := by
  exact
    S.evolution.exactForwardPacket_initial_gradient_increment
      I.normal I.normal_unit I.coordinates
      I.support I.support_compact
      F.Q (residual I S k hk nextEll hnext hnext1 F) k (mul_inv_cancel₀ hk.pos.ne')
      I.geometry I.halfBall I.delta_pos I.delta_le_one
      (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))
      F.errors x

end Euler.ParentPacketFrames.GeometryForwardChoice

namespace Euler.ParentPacketFrames.GeometryJoinedChoice

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {I : Euler.PacketInitial.Input U} {S : SmoothState I.parent}
  {k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)

/-- Whole-horizon bounds on the velocity gradient, the force gradient and the force quadratic
form of the child of a joined choice. -/
theorem physical_bounds
    (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
    (CM CH : ℝ)
    (hCM : ∀ (t : Icc (0 : ℝ) I.parent.T) x,
      ‖fderiv ℝ (fun y ↦ S.evolution.velocity (t, y)) x‖ ≤ CM)
    (hCH : ∀ (t : Icc (0 : ℝ) I.parent.T) x,
      ‖fderiv ℝ (S.evolution.force t) x‖ ≤ CH)
    (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦
          (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity
            (t,y)) x‖ ≤
      CM + I.geometry.hchild *
        (goodRatio + I.geometry.badRatio) +
        k^(-(1/4 : ℝ)) ∧
    ‖fderiv ℝ
        ((state I S k hk nextEll hnext hnext1 F hSym).evolution.force t)
        x‖ ≤
      CH + 2*CM*I.geometry.hchild *
        (goodRatio + I.geometry.badRatio) +
        k^(-(1/4 : ℝ)) ∧
    ∀ z : ℝ^3,
      ⟪fderiv ℝ
          ((state I S k hk nextEll hnext hnext1 F hSym).evolution.force t)
          x z, z⟫_ℝ ≤
        (I.low.K +
          2*CM*I.geometry.hchild *
            (I.geometry.δ*goodRatio + I.geometry.badRatio) +
          k^(-(1/4 : ℝ))) * ‖z‖^2 := by
  have h :=
    S.evolution.exactPacket_whole_horizon_low_bounds
      I.normal I.normal_unit I.coordinates
      I.support I.support_compact
      F.Q (residual I S k hk nextEll hnext hnext1 F) k (mul_inv_cancel₀ hk.pos.ne')
      I.geometry I.halfBall I.cutoff_support
      I.delta_pos I.delta_le_one
      (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))
      CM CH I.low.K F.errors
      hCM hCH
      (S.evolution.force_quadratic_upper_of_lowBounds I.low)
      t x
  exact ⟨h.1, Evolution.force_bounds_of_pressure_hessian
    (state I S k hk nextEll hnext hnext1 F hSym).evolution t x h.2⟩

/-- At time zero the child velocity gradient of a joined choice differs from the old one by at
most `hchild * badRatio + k^(-1/4)`. -/
theorem initial_gradient_bound
    (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
    (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦
          (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity
            (0,y)) x -
      fderiv ℝ (fun y ↦ S.evolution.velocity (0,y)) x‖ ≤
        I.geometry.hchild * I.geometry.badRatio +
          k^(-(1/4 : ℝ)) := by
  exact
    S.evolution.exactPacket_initial_gradient_increment
      I.normal I.normal_unit I.coordinates
      I.support I.support_compact
      F.Q (residual I S k hk nextEll hnext hnext1 F) k (mul_inv_cancel₀ hk.pos.ne')
      I.geometry I.halfBall I.cutoff_support
      I.delta_pos I.delta_le_one
      (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))
      F.errors x

end Euler.ParentPacketFrames.GeometryJoinedChoice
