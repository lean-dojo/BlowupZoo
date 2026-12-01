/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Child.Physical.Velocity
public import Euler.Packets.Lifted.Coefficient
public import Euler.Analysis.Cylinder.Lifted.Exact.JointDifferentiability
public import Euler.Packets.Physical.Fields.EulerTransform

/-!
# The child velocity is the corrected packet velocity

The child particle velocity is the pushforward `u + (I + DX)·a` of the graph coefficient `a` by the
parent map. When the graph coefficient is the lifted coefficient of the corrected packet, this is
`u + ℓ·κ·F(t, Y/ℓ)·W(t, graph(Y/ℓ))`, with the frame `F`, the corrected field tower `W` and the
parent inverse `Y`. This is the physical velocity of the corrected packet with the spatial scale `ℓ`
explicit.

## Main definitions

* `correctedPacketVelocity`: the velocity `u + ℓ·κ·F(t, Y/ℓ)·W(t, graph(Y/ℓ))` of the parent flow
  plus the corrected packet
* `packetInverse`: the rescaled inverse `(t,x) ↦ Y(t, ℓx)/ℓ` of the parent particle map

## Main results

* `correctedPacketVelocity_eq_physical`: the corrected packet velocity is `u` plus `ℓ` times the
  physical velocity of the packet at `(t, x/ℓ)`
* `graphPushforwardVelocity_corrected`: when the graph coefficient is the lifted corrected packet,
  the pushforward velocity is the corrected packet velocity
* `child_velocity_corrected`: the child velocity at `x` is the corrected packet velocity at the
  child position of `x`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set InnerProductSpace Euler.LiftedGradientSpace Euler.GraphInvariantFlow
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection Euler.GraphPressurePotential
  Euler.PacketPhysicalTransform

variable (A : Euler.ParentPacketFrames.Parent)
  {P : ℝ} [Fact (0 < P)] {C : Euler.AllOrderCorrectionData.Data P A.T}
  (B : Euler.AllOrderDriftCorrection.Budget P A.T_pos C)

/-- The velocity `u + ℓ·κ·F(t, Y/ℓ)·W(t, graph(Y/ℓ))` of the parent flow plus the corrected
packet. -/
@[expose] def correctedPacketVelocity (k : ℝ) (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  u t x + A.ell • (C.κ • A.frame.field t (A.ell⁻¹ • Y t x)
    ((B.correctedFieldTower P).pointField t (cylinderGraph P k C.direction (A.ell⁻¹ • Y t x))))

/-- The rescaled inverse `(t,x) ↦ Y(t, ℓx)/ℓ` of the parent particle map. -/
@[expose] def packetInverse (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) : ℝ^3 :=
  A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)

/-- The corrected packet velocity is `u` plus `ℓ` times the physical velocity of the packet at
`(t, x/ℓ)`. -/
theorem correctedPacketVelocity_eq_physical (k : ℝ)
    (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.correctedPacketVelocity B k Y u t x =
      u t x + A.ell • physicalVelocity C.κ k C.direction
        (fun q ↦ A.frame.realField A.T A.T_pos.le q.1 q.2)
        ((B.correctedFieldTower P).rawField A.T_pos.le) (A.packetInverse Y) (t,A.ell⁻¹ • x) := by
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  simp only [correctedPacketVelocity,Euler.PacketPhysicalTransform.physicalVelocity,
    Euler.PacketPhysicalTransform.inverseCoordinates,Euler.PacketPhysicalTransform.graphVelocity,
    Euler.PacketPhysicalTransform.spaceTimeGraph_apply, packetInverse, FieldTower.rawField,
        SmoothTimeField.realField_apply,
    projIcc_of_mem A.T_pos.le t.property,hx,cylinderGraph,coveringMap]

variable {raw : Euler.PacketProfileRecursion.VectorField}
  (V : Euler.PacketCylinderField.Field P A.T raw)
  (hV : C.approximation = V.toFieldTower)
  (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
  (hG : G.A = B.liftedPacketCoefficient P V)

include hV hG in
/-- When the graph coefficient is the lifted corrected packet, the pushforward velocity is the
corrected packet velocity. -/
private theorem graphPushforwardVelocity_corrected (k : ℝ)
    (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.graphPushforwardVelocity G k C.direction Y u t x = A.correctedPacketVelocity B k Y u t x := by
  have h := A.graphPushforwardVelocity_packet G k C.direction Y u C.κ
    (fun s q ↦ (B.correctedFieldTower P).pointField s (coveringMap P q))
    (by
      intro s q
      rw [hG]
      exact B.liftedPacketCoefficient_eq_corrected P V hV s q) t x
  simpa only [correctedPacketVelocity,graphLinear_apply,cylinderGraph,coveringMap] using h

include hV hG in
/-- The child velocity at `x` is the corrected packet velocity at the child position of `x`. -/
theorem child_velocity_corrected (k : ℝ)
    (hgraph : ∀ t q, graphConstraint k C.direction (G.A.field t q) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
    (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hYX : ∀ t x, Y t (A.position t x) = x)
    (hvelocity : ∀ t x, A.velocity.field t x = u t (A.position t x))
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (A.child G k C.direction hgraph nextEll hnext hnext1).velocity.field t x =
      A.correctedPacketVelocity B k Y u t
        ((A.child G k C.direction hgraph nextEll hnext hnext1).position t x) :=
  (A.child_velocity_pushforward G k C.direction hgraph nextEll hnext hnext1 Y u hYX hvelocity t
    x).trans
    (A.graphPushforwardVelocity_corrected B V hV G hG k Y u t _)

end Euler.ParentPacketFrames.Parent
