/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Packets.Exact.Pressure
import Euler.Construction.Parent.Packets.Exact.Divergence
public import Euler.Construction.Parent.Evolution.State

/-!
# The Euler evolution of the next parent

The corrected packet solution of §3.6 of the paper defines the next parent: its particle map is the
flow of the corrected velocity. The velocity stored in the child parent is the exact packet velocity
along the child particle map, and this gives the child `Evolution`. Its velocity, pressure and force
are the exact packet fields built from the old evolution; the flow, momentum and divergence laws of
the child follow from those of the old evolution and the correction solver.

## Main definitions

* `Euler.ParentPacketFrames.Evolution.child`: the Euler evolution over the child parent.

## Main results

* `Euler.ParentPacketFrames.Parent.child_velocity_exact`: the velocity of the child parent is the
  exact packet velocity along the child particle map.
* `Euler.ParentPacketFrames.Evolution.child_velocity`, `child_pressure`, `child_force`: the fields
  of the child evolution are the exact packet fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphInvariantFlow

variable (A : Euler.ParentPacketFrames.Parent)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)

variable {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
      (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  {raw : Euler.PacketProfileRecursion.VectorField}
  (V : Euler.PacketCylinderField.Field P A.T raw) (hV : Z = V.toFieldTower)
  (G : Euler.PhysicalGraphFlowBounds.Data P A.T) (hG : G.A = B.liftedPacketCoefficient P V)
  (k : ℝ) (hk : k * κ = 1) (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
  (hYX : ∀ t x, Y t (A.position t x) = x)
  (u : ℝ × ℝ^3 → ℝ^3)
  (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x = u (t, A.position t x))

include hV hG hYX hvelocity in
/-- The velocity of the child parent equals the exact packet velocity evaluated along the child
particle map. -/
private theorem child_velocity_exact (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (A.child G k m hgraph nextEll hnext hnext1).velocity.field t x =
      A.exactPacketVelocity m hm J support hSupport B residual k Y u
        (t,(A.child G k m hgraph nextEll hnext hnext1).position t x) := by
  have h := A.child_velocity_corrected B V hV G hG k hgraph nextEll hnext hnext1
    Y (fun s y ↦ u (s,y)) hYX hvelocity t x
  exact h.trans
    (A.exactPacketVelocity_eq_corrected m hm J support hSupport B residual k Y u t
      ((A.child G k m hgraph nextEll hnext hnext1).position t x)).symm

end Euler.ParentPacketFrames.Parent

namespace Euler.ParentPacketFrames.Evolution

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphInvariantFlow

variable {A : Parent} (E : Evolution A)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  {raw : Euler.PacketProfileRecursion.VectorField}
  (V : Euler.PacketCylinderField.Field P A.T raw) (hV : Z = V.toFieldTower)
  (G : Euler.PhysicalGraphFlowBounds.Data P A.T) (hG : G.A = B.liftedPacketCoefficient P V)
  (k : ℝ) (hk : k * κ = 1) (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- The Euler evolution over the child parent, with the exact packet velocity, pressure and
force. -/
@[expose] def child : Evolution (A.child G k m hgraph nextEll hnext hnext1) where
  inverse := E.inverse.child G k m hgraph nextEll hnext hnext1
  velocity := A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity
  pressure := A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field E.pressure
  force := A.exactPacketForce m hm J support hSupport B residual k E.inverse.field E.force
  force_continuous := A.exactPacketForce_continuous m hm J support hSupport B residual k
    E.inverse.field E.force E.inverse.continuous E.force_continuous
  velocity_match := by
    exact A.child_velocity_exact m hm J support hSupport B residual V hV G hG k
      hgraph nextEll hnext hnext1 E.inverse.field E.inverse.left_inverse E.velocity E.velocity_match
  velocity_differentiable := A.exactPacketVelocity_differentiableAt m hm J support hSupport B
    residual k E.inverse.field E.inverse.left_inverse E.inverse.right_inverse E.inverse.continuous
    E.velocity E.velocity_differentiable
  pressure_differentiable t x := by
    have hd := A.normalizedExactPressure_differentiableAt m hm J support hSupport B residual
      k hk E.inverse.field E.inverse.right_inverse E.inverse.continuous E.pressure
      E.pressure_differentiable t (A.ell⁻¹ • x)
    exact (hd.comp x ((A.ell⁻¹ • ContinuousLinearMap.id ℝ ℝ^3).differentiableAt)).const_mul
        (A.ell^2)
  pressure_gradient := A.exactPacketPressure_gradient m hm J support hSupport B residual
    k hk E.inverse.field E.inverse.right_inverse E.inverse.continuous E.pressure E.force
    E.pressure_differentiable E.pressure_gradient
  momentum_zero := A.exactPacket_momentum m hm J support hSupport B residual k hk E.inverse.field
    E.inverse.left_inverse E.inverse.right_inverse E.inverse.continuous E.velocity E.pressure
    E.velocity_match E.velocity_differentiable E.pressure_differentiable E.momentum_zero
  divergence_zero t ht x := by
    exact (A.exactPacket_euler m hm J support hSupport B residual k hk E.inverse.field
      E.inverse.left_inverse E.inverse.right_inverse E.inverse.continuous E.velocity E.pressure
      E.velocity_match E.velocity_differentiable E.pressure_differentiable E.momentum_zero
      E.divergence_zero t ht x).2

/-- The velocity of the child evolution is the exact packet velocity. -/
@[simp] theorem child_velocity :
    (E.child m hm J support hSupport B residual V hV G hG k hk hgraph nextEll hnext hnext1).velocity
      =
      A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity := by
  rfl

/-- The pressure of the child evolution is the exact packet pressure. -/
@[simp] theorem child_pressure :
    (E.child m hm J support hSupport B residual V hV G hG k hk hgraph nextEll hnext hnext1).pressure
      =
      A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field E.pressure := by
  rfl

/-- The force of the child evolution is the exact packet force. -/
@[simp] theorem child_force :
    (E.child m hm J support hSupport B residual V hV G hG k hk hgraph nextEll hnext hnext1).force =
      A.exactPacketForce m hm J support hSupport B residual k E.inverse.field E.force := by rfl

end Euler.ParentPacketFrames.Evolution
