/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Geometry.Volume

import Mathlib.LinearAlgebra.Determinant
public import Euler.Analysis.Physical.Graph.TimeFields
public import Euler.Packets.Parent.Data.Frames
import Euler.Packets.Flow.VolumeDivergence
public import Euler.Packets.Child.FieldTime

/-!
# The child particle map as the next parent

The child displacement composes the parent particle map with the physical graph flow, which changes
labels. Its Jacobian `I + D(child)` is the product of the two Jacobians, so determinant one passes
from parent and flow to the child, and the child displacement vanishes at time `0`. `child` packages
the composed displacement, velocity and acceleration, with their time derivatives, as the next
`Parent`, with a new spatial scale `nextEll ∈ (0,1]` chosen independently of the current one. The
child particle map is the parent map at the flowed label, the L² child fields of
`Euler.ChildParticleFieldBounds` agree with its fields, and an inverse of the parent map gives an
inverse of the child map.

## Main definitions

* `Euler.ParentPacketFrames.Parent.child`: the next parent: the parent particle map composed with
  the physical graph flow, with spatial scale `nextEll`
* `Euler.ParentPacketFrames.Parent.childInverse`: the inverse of the child particle map: the parent
  inverse `Y` followed by the backward graph flow

## Main results

* `displacement_jacobian`: the chain rule for the child displacement:
  `I + D(child)(x) = (I + DP(x + D(x)))(I + DD(x))`
* `Euler.ParentPacketFrames.Parent.child_particleMap`: the child particle map at `x` is the parent
  particle map at the flowed label of `x`
* `Euler.ParentPacketFrames.Parent.child_fields_match`: if the L² data `E t` store the parent and
  graph flow fields, the L² child displacement, velocity and acceleration agree with those of
  `child`
* `Euler.ParentPacketFrames.Parent.childInverse_left`: if `Y` is a left inverse of the parent map,
  `childInverse` is a left inverse of the child map
* `Euler.ParentPacketFrames.Parent.childInverse_right`: if `Y` is a right inverse of the parent map,
  `childInverse` is a right inverse of the child map
* `Euler.ParentPacketFrames.Parent.childInverse_joint_continuous`: if `Y` is jointly continuous, so
  is the child inverse

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.ChildParticleTime

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chain rule for the child displacement: `I + D(child)(x) = (I + DP(x + D(x)))(I + DD(x))`. -/
private theorem displacement_jacobian (P D : SmoothTimeField K E E) (t : K) (x : E) :
    ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x =
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).comp
        (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x) := by
  have hi := (hasFDerivAt_id x).add ((D.smooth t).differentiable (by simp) x).hasFDerivAt
  have ho := (hasFDerivAt_id (x+D.field t x)).add
    ((P.smooth t).differentiable (by simp) (x+D.field t x)).hasFDerivAt
  have hc := ho.comp x hi
  have hh := (hasFDerivAt_id x).add
    (((displacement P D).smooth t).differentiable (by simp) x).hasFDerivAt
  apply hh.unique
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y ↦ map_composition P D t y)

/-- If the parent and label Jacobians have determinant one everywhere, so does the child
Jacobian. -/
private theorem displacement_det_one
    (P D : SmoothTimeField K E E) (t : K)
    (hP : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) y).det = 1)
    (hD : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) y).det = 1)
    (x : E) :
    (ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x).det=1 := by
  rw [displacement_jacobian]
  change LinearMap.det
    ((ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).toLinearMap.comp
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).toLinearMap)=1
  rw [LinearMap.det_comp]
  change (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).det *
    (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).det=1
  rw [hP,hD,mul_one]

end Euler.ChildParticleTime

namespace Euler.PhysicalGraphFlowBounds.Data

open Set Euler.SmoothBanachFlow Euler.GraphInvariantFlow

variable {P T : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P T)
  (k : ℝ) (m : ℝ^3) (ell : ℝ)

/-- The physical graph flow displacement vanishes at time `0`. -/
private theorem physicalDisplacementCoefficient_zero (x : ℝ^3) :
    (G.physicalDisplacementCoefficient k m ell).field ⟨0,le_rfl,G.time_nonneg⟩ x=0 := by
  rw [physicalDisplacementCoefficient, physicalCoefficient_apply,
      G.coverDisplacementCoefficient_apply]
  simp only [(flowData T G.time_nonneg G.A).forward_zero,sub_self,Prod.fst_zero,smul_zero]

/-- Under the graph constraint, the physical graph flow has Jacobian determinant one. -/
private theorem physicalDisplacementCoefficient_det_one
    (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (ContinuousLinearMap.id ℝ (ℝ^3) +
      fderiv ℝ
      ((G.physicalDisplacementCoefficient k m ell).field t : ℝ^3 → ℝ^3) x).det=1 := by
  let C := G.physicalDisplacementCoefficient k m ell
  have he : (fun y ↦ y+C.field t y) =
      (flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t := by
    funext y
    change y+(G.physicalDisplacementCoefficient k m ell).field t y=_
    rw [G.physicalDisplacementCoefficient_eq k m ell hell,
      G.displacementField_eq k m hgraph ell hell,displacement_eq]
    abel
  have hj : fderiv ℝ (fun y ↦ y+C.field t y) x =
      ContinuousLinearMap.id ℝ (ℝ^3) + fderiv ℝ (C.field t : ℝ^3 → ℝ^3) x :=
    ((hasFDerivAt_id x).add ((C.smooth t).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he] at hj
  change (ContinuousLinearMap.id ℝ (ℝ^3) + fderiv ℝ (C.field t : ℝ^3 → ℝ^3) x).det=1
  rw [← hj]
  exact forward_det_one T G.time_nonneg (physicalCoefficient k m T G.A ell)
    (physicalCoefficient_trace_zero k m T G.A hgraph G.divergence ell) t x

/-- If the parent displacement vanishes at time `0`, so does the child displacement. -/
private theorem childDisplacementCoefficient_zero
    (PD : SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3))
    (hPD : ∀ x, PD.field ⟨0, le_rfl, G.time_nonneg⟩ x = 0) (x : ℝ^3) :
    (Euler.ChildParticleTime.displacement PD (G.physicalDisplacementCoefficient k m ell)).field
      ⟨0,le_rfl,G.time_nonneg⟩ x=0 := by
  rw [Euler.ChildParticleTime.displacement_apply,G.physicalDisplacementCoefficient_zero,
    add_zero,hPD]

/-- If the parent Jacobian has determinant one, so does the child Jacobian. -/
private theorem childDisplacementCoefficient_det_one
    (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0) (hell : 0 < ell)
    (PD : SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3))
    (hPD : ∀ t x, (ContinuousLinearMap.id ℝ (ℝ^3) +
      fderiv ℝ (PD.field t : ℝ^3 → ℝ^3) x).det = 1)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (ContinuousLinearMap.id ℝ (ℝ^3) +
      fderiv ℝ
        ((Euler.ChildParticleTime.displacement PD (G.physicalDisplacementCoefficient k m ell)).field
          t :
          ℝ^3 → ℝ^3) x).det=1 :=
  Euler.ChildParticleTime.displacement_det_one PD (G.physicalDisplacementCoefficient k m ell) t
    (hPD t) (G.physicalDisplacementCoefficient_det_one k m ell hgraph hell t) x

end Euler.PhysicalGraphFlowBounds.Data

namespace Euler.ParentPacketFrames.Parent

open Set Euler.SmoothBanachFlow Euler.GraphInvariantFlow Euler.PacketVolumeDivergence MeasureTheory

variable (A : Euler.ParentPacketFrames.Parent)

/-- The parent Jacobian has determinant one, read from the matrix form stored in `Parent`. -/
private theorem displacement_det_one (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (ContinuousLinearMap.id ℝ ℝ^3 +
      fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) x).det=1 := by
  have h := A.determinant t (A.ell⁻¹ • x)
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  simpa only [hx,operatorMatrix_det] using h

variable {P : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
  (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- The next parent: the parent particle map composed with the physical graph flow, with spatial
scale `nextEll`. -/
@[expose] def child : Euler.ParentPacketFrames.Parent where
  T := A.T
  T_pos := A.T_pos
  ell := nextEll
  ell_pos := hnext
  ell_le_one := hnext1
  displacement := Euler.ChildParticleTime.displacement A.displacement
    (G.physicalDisplacementCoefficient k m A.ell)
  velocity := Euler.ChildParticleTime.velocity A.displacement A.velocity
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)
  acceleration := Euler.ChildParticleTime.acceleration A.displacement A.velocity A.acceleration
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)
    (G.physicalAccelerationCoefficient k m A.ell)
  displacement_time := Euler.ChildParticleTime.displacement_time A.displacement_time
    (G.physicalDisplacementCoefficient_time k m A.ell)
  velocity_time := Euler.ChildParticleTime.velocity_time A.displacement_time A.velocity_time
    (G.physicalDisplacementCoefficient_time k m A.ell)
    (G.physicalVelocityCoefficient_time k m A.ell)
  initial := by exact G.childDisplacementCoefficient_zero k m A.ell A.displacement A.initial
  determinant t x := by
    rw [operatorMatrix_det]
    exact G.childDisplacementCoefficient_det_one k m A.ell hgraph A.ell_pos
      A.displacement A.displacement_det_one t (nextEll • x)

/-- The child particle map at `x` is the parent particle map at the flowed label of `x`. -/
theorem child_particleMap (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x =
      let y := (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x
      y+A.displacement.field t y := by
  change x+(Euler.ChildParticleTime.displacement A.displacement
    (G.physicalDisplacementCoefficient k m A.ell)).field t x=_
  rw [Euler.ChildParticleTime.map_composition]
  have hi : x+(G.physicalDisplacementCoefficient k m A.ell).field t x =
      (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x := by
    rw [G.physicalDisplacementCoefficient_eq k m A.ell A.ell_pos,
      G.displacementField_eq k m hgraph A.ell A.ell_pos,Euler.SmoothBanachFlow.displacement_eq]
    abel
  rw [hi]

/-- If the L² data `E t` store the parent and graph flow fields, the L² child displacement,
velocity and acceleration agree with those of `child`. -/
theorem child_fields_match
    (E : Icc (0 : ℝ) A.T → Euler.ChildParticleFieldBounds.Data)
    (hD : ∀ t x, (E t).parentDisplacement.field x = A.displacement.field t x)
    (hV : ∀ t x, (E t).parentVelocity.field x = A.velocity.field t x)
    (hW : ∀ t x, (E t).parentAcceleration.field x = A.acceleration.field t x)
    (hd : ∀ t, (E t).displacement = G.displacementField k m A.ell A.ell_pos t)
    (hv : ∀ t, (E t).velocity = G.velocityField k m A.ell A.ell_pos t)
    (hw : ∀ t, (E t).acceleration = G.accelerationFieldL2 k m A.ell A.ell_pos t)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (E t).childDisplacement.field x=(A.child G k m hgraph nextEll hnext hnext1).displacement.field t
      x ∧
    (E t).childVelocity.field x=(A.child G k m hgraph nextEll hnext hnext1).velocity.field t x ∧
    (E t).childAcceleration.field x=(A.child G k m hgraph nextEll hnext hnext1).acceleration.field t
      x := by
  let H : Euler.ChildParticleTime.Representation E A.displacement A.velocity A.acceleration
      (G.physicalDisplacementCoefficient k m A.ell)
      (G.physicalVelocityCoefficient k m A.ell)
      (G.physicalAccelerationCoefficient k m A.ell) :=
    { parentDisplacement := hD
      parentVelocity := hV
      parentAcceleration := hW
      displacement := by
        intro u y
        rw [hd]
        exact (G.physicalDisplacementCoefficient_eq k m A.ell A.ell_pos u y).symm
      velocity := by
        intro u y
        rw [hv]
        exact (G.physicalVelocityCoefficient_eq k m A.ell A.ell_pos u y).symm
      acceleration := by
        intro u y
        rw [hw]
        exact (G.physicalAccelerationCoefficient_eq k m A.ell A.ell_pos u y).symm }
  exact ⟨H.childDisplacement_field t x,H.childVelocity_field t x,H.childAcceleration_field t x⟩

/-- The inverse of the child particle map: the parent inverse `Y` followed by the backward graph
flow. -/
def childInverse (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t (Y t x)

/-- If `Y` is a left inverse of the parent map, `childInverse` is a left inverse of the child
map. -/
theorem childInverse_left (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hYX : ∀ t x, Y t (x + A.displacement.field t x) = x)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.childInverse G k m Y t
      (x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x)=x := by
  rw [A.child_particleMap G k m hgraph nextEll hnext hnext1]
  change (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t
    (Y t (_+A.displacement.field t _))=x
  rw [hYX]
  exact (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward_forward t x

/-- If `Y` is a right inverse of the parent map, `childInverse` is a right inverse of the child
map. -/
theorem childInverse_right (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hXY : ∀ t x, Y t x + A.displacement.field t (Y t x) = x)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.childInverse G k m Y t x+
      (A.child G k m hgraph nextEll hnext hnext1).displacement.field t
        (A.childInverse G k m Y t x)=x := by
  rw [A.child_particleMap G k m hgraph nextEll hnext hnext1]
  change
    (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t
        ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t (Y t x)) +
      A.displacement.field t
        ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t
          ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t
              (Y t x)))=x
  rw [(flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward_backward]
  exact hXY t x

/-- If `Y` is jointly continuous, so is the child inverse. -/
theorem childInverse_joint_continuous (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hY : Continuous (Function.uncurry Y)) :
    Continuous (Function.uncurry (A.childInverse G k m Y)) :=
  (flowData A.T G.time_nonneg
    (physicalCoefficient k m A.T G.A A.ell)).backward_joint_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk hY)

end Euler.ParentPacketFrames.Parent
