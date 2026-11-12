/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Child.Physical.Parent
public import Euler.Packets.Parent.Data.PhysicalCoefficients

/-!
# The child velocity as an Eulerian pushforward

The child particle map is the parent map at the flowed label, so its velocity at `x` is the parent
velocity plus `(I + DX)` applied to the graph velocity at the flowed label. With a parent inverse
`Y` and a parent Eulerian velocity `u`, this is the Eulerian velocity `u + (I + DX(Y))·a(Y)` at the
child position, where `a` is the physical graph coefficient. When the graph coefficient is a lifted
transport direction `κ·F·z`, the pushforward takes the packet form
`u + ℓ·κ·F(t, Y/ℓ)·z(t, graph(Y/ℓ))`.

## Main definitions

* `Euler.ParentPacketFrames.Parent.graphPushforwardVelocity`: the Eulerian velocity
  `u + (I + DX(Y))·a(Y)` of the parent flow plus the pushed-forward graph coefficient `a`

## Main results

* `physicalDisplacementCoefficient_position`: under the graph constraint, `x + displacement` is the
  forward physical graph flow
* `physicalVelocityCoefficient_material`: under the graph constraint, the flow velocity coefficient
  is the graph coefficient along the flow
* `Euler.ParentPacketFrames.Parent.child_position`: the child position is the parent position at the
  forward flowed label
* `Euler.ParentPacketFrames.Parent.child_velocity_formula`: the child velocity is the parent
  velocity plus `(I + DX)` applied to the graph velocity at the flowed label
* `Euler.ParentPacketFrames.Parent.child_velocity_pushforward`: with a parent inverse `Y` and
  Eulerian parent velocity `u`, the child velocity at `x` is the pushforward velocity at the child
  position
* `Euler.ParentPacketFrames.Parent.graphPushforwardVelocity_packet`: if the graph coefficient is
  `κ·transportDirection` of `z`, the pushforward velocity is `u + ℓ·κ·F(t, Y/ℓ)·z(t, graph(Y/ℓ))`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PhysicalGraphFlowBounds.Data

open Set Euler.LiftedGradientSpace Euler.GraphInvariantFlow Euler.SmoothBanachFlow

variable {P T : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P T)
  (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell)
  (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)

include hgraph hell in
/-- Under the graph constraint, `x + displacement` is the forward physical graph flow. -/
private theorem physicalDisplacementCoefficient_position (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    x+(G.physicalDisplacementCoefficient k m ell).field t x =
      (flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t x := by
  rw [G.physicalDisplacementCoefficient_eq k m ell hell,
    G.displacementField_eq k m hgraph ell hell,displacement_eq]
  abel

include hgraph hell in
/-- Under the graph constraint, the flow velocity coefficient is the graph coefficient along the
flow. -/
private theorem physicalVelocityCoefficient_material (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.physicalVelocityCoefficient k m ell).field t x =
      (physicalCoefficient k m T G.A ell).field t
        ((flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t x) := by
  rw [G.physicalVelocityCoefficient_eq k m ell hell,G.velocityField_eq k m hgraph ell hell]
  rfl

end Euler.PhysicalGraphFlowBounds.Data

namespace Euler.ParentPacketFrames.Parent

open Set Euler.LiftedGradientSpace Euler.GraphInvariantFlow Euler.SmoothBanachFlow
  Euler.MetricTransport

variable (A : Euler.ParentPacketFrames.Parent)
  {P : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
  (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- The Eulerian velocity `u + (I + DX(Y))·a(Y)` of the parent flow plus the pushed-forward graph
coefficient `a`. -/
def graphPushforwardVelocity (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  u t x +
    (ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) (Y t x))
    ((physicalCoefficient k m A.T G.A A.ell).field t (Y t x))

/-- The child position is the parent position at the forward flowed label. -/
private theorem child_position (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (A.child G k m hgraph nextEll hnext hnext1).position t x =
      A.position t
      ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x) :=
  A.child_particleMap G k m hgraph nextEll hnext hnext1 t x

/-- The child velocity is the parent velocity plus `(I + DX)` applied to the graph velocity at
the flowed label. -/
private theorem child_velocity_formula (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (A.child G k m hgraph nextEll hnext hnext1).velocity.field t x =
      let y := (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x
      A.velocity.field t y +
        (ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) y)
          ((physicalCoefficient k m A.T G.A A.ell).field t y) := by
  change (Euler.ChildParticleTime.velocity A.displacement A.velocity
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)).field t
        x=_
  rw [Euler.ChildParticleTime.velocity_apply,
    G.physicalDisplacementCoefficient_position k m A.ell A.ell_pos hgraph,
    G.physicalVelocityCoefficient_material k m A.ell A.ell_pos hgraph]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply]
  abel

/-- With a parent inverse `Y` and Eulerian parent velocity `u`, the child velocity at `x` is the
pushforward velocity at the child position. -/
theorem child_velocity_pushforward (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hYX : ∀ t x, Y t (A.position t x) = x)
    (hvelocity : ∀ t x, A.velocity.field t x = u t (A.position t x))
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (A.child G k m hgraph nextEll hnext hnext1).velocity.field t x =
      A.graphPushforwardVelocity G k m Y u t
        ((A.child G k m hgraph nextEll hnext hnext1).position t x) := by
  rw [A.child_velocity_formula G k m hgraph nextEll hnext hnext1,graphPushforwardVelocity,
    A.child_position G k m hgraph nextEll hnext hnext1,hYX]
  dsimp only
  rw [hvelocity]

/-- If the graph coefficient is `κ·transportDirection` of `z`, the pushforward velocity is
`u + ℓ·κ·F(t, Y/ℓ)·z(t, graph(Y/ℓ))`. -/
theorem graphPushforwardVelocity_packet
    (Y u : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (κ : ℝ)
    (z : Icc (0 : ℝ) A.T → LiftTangent → ℝ^3)
    (hlift : ∀ t q, G.A.field t q = transportDirection κ m (z t q))
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.graphPushforwardVelocity G k m Y u t x =
      u t x + A.ell • (κ • A.frame.field t (A.ell⁻¹ • Y t x)
        (z t (graphLinear k m (A.ell⁻¹ • Y t x)))) := by
  rw [graphPushforwardVelocity,physicalCoefficient_apply,hlift]
  change u t x +
    (ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) (Y t x))
      (A.ell • (κ • z t (graphLinear k m (A.ell⁻¹ • Y t x))))=_
  rw [map_smul,map_smul,A.frame_apply]
  have hx : A.ell • (A.ell⁻¹ • Y t x)=Y t x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rw [hx]

end Euler.ParentPacketFrames.Parent
