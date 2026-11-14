/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Construction.Parent.Packets.Fields.Parity
public import Euler.Packets.Parent.Data.JoinedInput
import Euler.Packets.Lifted.Parity
public import Euler.Packets.Forward.Initialized.Correction.Data
public import Euler.Construction.Parent.Evolution.Child.Basic
public import Euler.Construction.Parent.Evolution.Sobolev.Basic
public import Euler.Construction.Parent.Packets.Fields.SobolevFields

/-!
# The recursive smooth state

A `SmoothState` over a parent is the data carried from one packet to the next: an Euler evolution,
its Sobolev fields in every order, label bounds for the particle map and oddness data. The state
passes to the child parent built from a packet. Oddness of the parent fields supplies parity data
for both initialized correction branches, and the corrected coefficient, hence the child particle
map, is again odd. The child Sobolev fields are the parent fields plus the exact packet fields used
for the child particle map. Oddness makes the Eulerian velocity and force odd, and the velocity
vanishes at the origin. The spatial velocity gradient is continuous up to the endpoints. These are
the smooth odd exact Euler solutions of §5.4 (i) of the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.OddData

open Set Euler.SpatialCutoffs Euler.PacketTerminalDatum Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.CorrectionAssembly Euler.TimeIntervalRestriction
  Euler.GraphInvariantFlow Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection

variable {A : Parent} (O : OddData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ S) (α : ℝ)

include O hSym

/-- Odd parent data and a symmetric support give parity data for the forward-initialized
correction. -/
theorem parityData_forwardCorrection (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    ParityData period
      (forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm R S hS H) N hN k hk) :=
  parityData_forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
    δ hδ ξ hs α (O.evenData_meanData H) hSym O.frame_even O.strain_even
    (A.sourceAgreement m hm R S hS H) N hN k hk

/-- Odd parent data and a symmetric support give parity data for the joined initialized
correction at activation time `τ`. -/
theorem parityData_joinedCorrection (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    ParityData period
      (initializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
        τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α
        (A.sourceAgreement m hm R S hS H) N hN k hk) := by
  apply parityData_initializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
    τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α
    (O.evenData_meanData H) hSym O.frame_even O.strain_even
    _ (A.sourceAgreement m hm R S hS H) N hN k hk
  intro t x
  exact O.curvature_even (initialInclusion A.T τ hτT.le t) x

omit hSym [CompleteSpace U] in
/-- Oddness passes to the child parent built from a correction budget with parity data. -/
private theorem child_of_parityData {P : ℝ} [Fact (0 < P)]
    {C : Euler.AllOrderCorrectionData.Data P A.T} (B : Budget P A.T_pos C) (E : ParityData P C)
    {raw : VectorField} (V : Field P A.T raw) (hV : C.approximation = V.toFieldTower)
    (G : Euler.PhysicalGraphFlowBounds.Data P A.T) (hG : G.A = B.liftedPacketCoefficient P V)
    (k : ℝ) (hgraph : ∀ t z, graphConstraint k C.direction (G.A.field t z) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1) :
    OddData (A.child G k C.direction hgraph nextEll hnext hnext1) := by
  apply O.child G _ k C.direction hgraph nextEll hnext hnext1
  intro t
  rw [hG]
  exact B.liftedPacketCoefficient_odd P V hV E t

end Euler.ParentPacketFrames.OddData

namespace Euler.ParentPacketFrames.SobolevData

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphInvariantFlow EulerLpTranslation
  EulerLpTranslation.SmoothL2Field

variable {A : Parent} {E : Evolution A} (F : SobolevData E) (L : LabelData A)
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

/-- The Sobolev data of the child evolution: parent velocity and force plus the exact packet
velocity and force fields. -/
def child : SobolevData
    (E.child m hm J support hSupport B residual V hV G hG k hk hgraph nextEll hnext hnext1) where
  velocity t := addField (F.velocity t)
    (L.packetVelocityField E.inverse m hm J support hSupport P κ
      (exactPacketOfResidual P B residual).velocity k t)
  force t := addField (F.force t)
    (L.packetForceField E.inverse m hm J support hSupport P κ
      (exactPacketOfResidual P B residual).pressure k t)
  velocity_match t x := by
    erw [Evolution.child_velocity,A.exactPacketVelocity_eq_corrected]
    erw [addField_field,L.packetVelocityField_apply]
    change E.velocity (t,x)+_=(F.velocity t).field x+_
    erw [F.velocity_match]
    rfl
  force_match t x := by
    erw [Evolution.child_force]
    erw [Parent.exactPacketForce,addField_field,F.force_match,L.packetForceField_apply]
    simp only [ExactLiftedPacket.graphPressure,map_smul]
    rfl
  velocity_continuous := continuous_jetLp_addField _ _ F.velocity_continuous
    (L.packetVelocityField_continuous E.inverse m hm J support hSupport P κ
      (exactPacketOfResidual P B residual).velocity k)
  force_continuous := continuous_jetLp_addField _ _ F.force_continuous
    (L.packetForceField_continuous E.inverse m hm J support hSupport P κ
      (exactPacketOfResidual P B residual).pressure k)

end Euler.ParentPacketFrames.SobolevData

namespace Euler.ParentPacketFrames.Evolution

open Set

variable {A : Parent} (E : Evolution A) (O : OddData A)

include O

/-- The parent strain at the origin is the Eulerian velocity gradient at the origin. -/
theorem strain_origin (t : Icc (0 : ℝ) A.T) :
    A.strain.field t 0=fderiv ℝ (fun y ↦ E.velocity (t,y)) 0 := by
  rw [E.strain_eq,smul_zero,O.position_zero]

end Euler.ParentPacketFrames.Evolution

namespace Euler.ParentPacketFrames

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphInvariantFlow Euler.CorrectionAssembly

/-- The state maintained along the iteration over a parent: an Euler evolution, its Sobolev data,
label bounds for the particle map, and oddness data. -/
structure SmoothState (A : Parent) where
  /-- The Euler evolution whose flow is the particle map of `A`. -/
  evolution : Evolution A
  /-- The velocity and pressure force as smooth Sobolev fields in every order. -/
  regularity : SobolevData evolution
  /-- The label bounds of the particle map. -/
  labels : LabelData A
  /-- The central symmetry of the parent displacement. -/
  odd : OddData A

namespace SmoothState

variable {A : Parent} (S : SmoothState A)

/-- The state restricted to `[0,T]`. -/
@[expose] def restrictTime (T : ℝ) (hT : 0 < T) (hTA : T ≤ A.T) :
    SmoothState (A.restrictTime T hT hTA) where
  evolution := S.evolution.restrictTime T hT hTA
  regularity := S.regularity.restrictTime T hT hTA
  labels := S.labels.restrictTime T hT hTA
  odd := S.odd.restrictTime T hT hTA

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  {raw : Euler.PacketProfileRecursion.VectorField}
  (V : Euler.PacketCylinderField.Field P A.T raw) (hV : Z = V.toFieldTower)
  (symmetry : ParityData P (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (G : Euler.PhysicalGraphFlowBounds.Data P A.T) (hG : G.A = B.liftedPacketCoefficient P V)
  (k : ℝ) (hk : k * κ = 1) (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- The state over the child parent built from a packet with parity data, given label data for
the child. -/
@[expose] def packetChild (labels : LabelData (A.child G k m hgraph nextEll hnext hnext1)) :
    SmoothState (A.child G k m hgraph nextEll hnext hnext1) where
  evolution := S.evolution.child m hm J support hSupport B residual V hV G hG k hk hgraph
    nextEll hnext hnext1
  regularity := S.regularity.child S.labels m hm J support hSupport B residual V hV G hG k hk hgraph
    nextEll hnext hnext1
  labels := labels
  odd := by exact S.odd.child_of_parityData B symmetry V hV G hG k hgraph nextEll hnext hnext1

end SmoothState
end Euler.ParentPacketFrames
