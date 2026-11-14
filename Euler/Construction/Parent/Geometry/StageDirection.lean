/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.FrameReframe
public import Euler.Packets.Parent.Data.JoinedInput

/-!
# Source directions for the next stage

A parent frame at time `τ` fixes the ray `m(τ)` and the transverse vector `v(τ)`; their unit cross
product `crossDirection` is the normal of the next source plane. On the activation branch
(`0 < τ < T`) the normal is pulled back through the parent deformation at time `τ`, giving
`activationNormal`, and the transverse data, frame and history are rebuilt over its reference plane.
On the forward branch (`τ = 0`) the cross direction itself is the new normal. In both branches the
normal-choice identity holds by `rfl`, and the scalar frame parameters are those of the older frame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ParentFrame

open Set InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames
  Euler.TransversePacketProvider Euler.TransverseFrameCoordinates Euler.PacketMovingFrame
  Euler.PacketNormalizedPrimary Euler.PacketCrossProduct

variable {A : Parent} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {m : ℝ^3} {hm : ‖m‖ = 1} {R : U ≃ₗᵢ[ℝ] referencePlane m}
  {S : Set ℝ^3} {hS : IsCompact S} {τ : ℝ}
  (P : ParentFrame (A.transverseData m hm R S hS) τ)

/-- The unit cross product `unit (m τ) × unit (v τ)` of the older ray and transverse vector. -/
@[expose] def crossDirection : ℝ^3 := cross (unit (P.m τ)) (unit (P.v τ))

/-- The cross direction has norm one, because the ray and the transverse vector are orthogonal. -/
theorem crossDirection_unit (hτT : τ ≤ A.T) : ‖P.crossDirection‖=1 := by
  exact (frame_orthonormal (unit (P.m τ)) (unit (P.v τ))
    (unit_inner_self (P.ray_nonzero τ ⟨le_rfl,hτT⟩))
    (unit_inner_self (P.velocity_nonzero τ ⟨le_rfl,hτT⟩))
    (unit_inner_zero (P.tangent τ ⟨le_rfl,hτT⟩))).norm_eq_one 2

/-- The cross direction is nonzero. -/
private theorem crossDirection_ne_zero (hτT : τ ≤ A.T) : P.crossDirection ≠ 0 := by
  intro hz
  have h := P.crossDirection_unit hτT
  rw [hz,norm_zero] at h
  norm_num at h

variable (hτ : 0 < τ) (hτT : τ < A.T)

/-- The activation normal: the unit vector along the adjoint of the parent deformation at time
`τ` applied to the cross direction. -/
@[expose] def activationNormal : ℝ^3 :=
  activationDirection ((A.transverseData m hm R S hS).deformationEquiv ⟨τ,hτ.le,hτT.le⟩ 0)
    P.crossDirection

/-- The activation normal has norm one. -/
theorem activationNormal_unit : ‖P.activationNormal hτ hτT‖=1 :=
  activationDirection_unit _ (P.crossDirection_ne_zero hτT.le)

/-- The parent transverse data with the activation normal and the identity reference isometry. -/
@[expose] def activationData : Data (referencePlane (P.activationNormal hτ hτT)) :=
  A.transverseData (P.activationNormal hτ hτT) (P.activationNormal_unit hτ hτT)
    (LinearIsometryEquiv.refl ℝ (referencePlane (P.activationNormal hτ hτT))) S hS

/-- The older frame reframed over the activation data. -/
@[expose] def activationFrame : ParentFrame (P.activationData hτ hτT) τ :=
  P.reframe (P.activationNormal hτ hτT) (P.activationNormal_unit hτ hτT)
    (LinearIsometryEquiv.refl ℝ (referencePlane (P.activationNormal hτ hτT)))

/-- The normal of the activation data is the activation direction of the reframed cross product. -/
theorem activation_normal_choice :
    (P.activationData hτ hτT).m₀=
      activationDirection ((P.activationData hτ hτT).deformationEquiv ⟨τ,hτ.le,hτT.le⟩ 0)
        (cross (unit ((P.activationFrame hτ hτT).m τ))
          (unit ((P.activationFrame hτ hτT).v τ))) := by rfl

/-- The activation frame has the same scalar parameters as the older frame. -/
theorem activation_parameters :
    (P.activationFrame hτ hτT).a=P.a ∧ (P.activationFrame hτ hτT).sigma=P.sigma ∧
      (P.activationFrame hτ hτT).shear=P.shear ∧ (P.activationFrame hτ hτT).epsilon=P.epsilon ∧
      (P.activationFrame hτ hτT).horizon=P.horizon ∧ (P.activationFrame hτ hτT).G=P.G ∧
      (P.activationFrame hτ hτT).error=P.error := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The activation history of the parent over the activation data, started at time `τ`. -/
@[expose] def activationHistory (H : LowBounds A) :
    HistoryData ((P.activationData hτ hτT).initial τ hτ hτT.le) :=
  A.historyOn H (P.activationNormal hτ hτT) (P.activationNormal_unit hτ hτT)
    (LinearIsometryEquiv.refl ℝ (referencePlane (P.activationNormal hτ hτT))) S hS τ hτ hτT

end Euler.PacketSourceGeometry.ParentFrame

namespace Euler.PacketSourceGeometry.ParentFrame

open Set InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames
  Euler.TransversePacketProvider Euler.TransverseFrameCoordinates Euler.PacketMovingFrame
  Euler.PacketNormalizedPrimary Euler.PacketCrossProduct

variable {A : Parent} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {m : ℝ^3} {hm : ‖m‖ = 1} {R : U ≃ₗᵢ[ℝ] referencePlane m}
  {S : Set ℝ^3} {hS : IsCompact S}
  (P : ParentFrame (A.transverseData m hm R S hS) 0)

/-- The parent transverse data with the cross direction as normal, for the forward branch at
`τ = 0`. -/
@[expose] def forwardData : Data (referencePlane P.crossDirection) :=
  A.transverseData P.crossDirection (P.crossDirection_unit A.T_pos.le)
    (LinearIsometryEquiv.refl ℝ (referencePlane P.crossDirection)) S hS

/-- The older frame reframed over the forward data. -/
@[expose] def forwardFrame : ParentFrame P.forwardData 0 :=
  P.reframe P.crossDirection (P.crossDirection_unit A.T_pos.le)
    (LinearIsometryEquiv.refl ℝ (referencePlane P.crossDirection))

/-- The normal of the forward data is the cross product of the reframed ray and transverse
vector. -/
theorem forward_normal_choice : P.forwardData.m₀=
    cross (unit (P.forwardFrame.m 0)) (unit (P.forwardFrame.v 0)) := by rfl

/-- The forward frame has the same scalar parameters as the older frame. -/
theorem forward_parameters :
    P.forwardFrame.a=P.a ∧ P.forwardFrame.sigma=P.sigma ∧
      P.forwardFrame.shear=P.shear ∧ P.forwardFrame.epsilon=P.epsilon ∧
      P.forwardFrame.horizon=P.horizon ∧ P.forwardFrame.G=P.G ∧ P.forwardFrame.error=P.error :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Euler.PacketSourceGeometry.ParentFrame
