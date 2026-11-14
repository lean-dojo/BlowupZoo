/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Geometry.Volume
import Euler.Packets.Flow.VolumeDivergence

public import Euler.Packets.Parent.Data.ParticleInverse
import Euler.Analysis.Smooth.Flow.Deformation.Basic
import Euler.Analysis.Smooth.TimeField.Restriction

/-!
# Parent particle data from a smooth base flow

A smooth divergence-free velocity `field` on `[0,T]` with Gevrey bounds `‖∂ⁿ field‖ ≤ B Rⁿ (n!)²`
and `B R T ≤ 1/8` generates an ordinary flow map, which is parent particle data in the sense of
`Euler.ParentPacketFrames.Parent`. This is the particle map `X_B` of the base solution `U_B` in §5.1
of the paper. The displacement `X − id`, the material velocity and the material acceleration come
from the flow-jet estimates in `Euler.Analysis.Smooth.Flow.Deformation.Basic`; volume preservation
gives the unit Jacobian. `horizon` shortens an arbitrary interval so that the smallness hypothesis
holds, and `ofInterval` builds an `Input` from a velocity on the original interval.

## Main definitions

* `Input.displacement`: the flow displacement `X(t,x) − x`, as a smooth time field
* `Input.velocity`: the material velocity `field(t, X(t,x))`, the time derivative of the
  displacement
* `Input.acceleration`: the material acceleration `∂ₜ field + (∇ field) field` evaluated along the
  flow
* `Input.parent`: the parent particle data of the flow at label scale `ell ∈ (0,1]`
* `Input.particleInverse`: the inverse particle map, given by the backward flow
* `horizon`: the shortened horizon `min T (1/(8(1+BR)))`, on which `B R t ≤ 1/8`
* `ofInterval`: the flow input obtained by restricting a smooth divergence-free velocity on `[0,T]`
  with Gevrey bounds to the shortened horizon `horizon T B R`

## Main results

* `Input.displacement_time`: the displacement has the material velocity as time derivative
* `Input.velocity_time`: the material velocity has the material acceleration as time derivative
* `Input.displacement_initial`: the displacement vanishes at time zero
* `Input.displacement_det`: the flow of a divergence-free field preserves volume:
  `det(I + ∇(X − id)) = 1`
* `Input.parent_position`: the parent position map is the forward flow
* `Input.parent_velocity`: the parent velocity is the base field evaluated at the particle position
* `horizon_small`: on the shortened horizon the short-time condition `B R T ≤ 1/8` holds

## Implementation notes

The `private local instance` lines only speed up elaboration of the multilinear jet spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseParent

open Set MeasureTheory EulerSmoothLimit Euler.SmoothBanachFlow
  Euler.ParentPacketFrames Euler.VolterraConvolution Euler.TimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) :=
  inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- A smooth base velocity on `[0,T]` ready for the flow construction: `field` with time
derivative `derivative`, divergence zero at every time, and Gevrey jet bounds
`‖∂ⁿ field‖ ≤ B Rⁿ (n!)²` with `B ≥ 0`, `R > 0` and the short-time condition `B R T ≤ 1/8`. -/
structure Input where
  /-- The time horizon. -/
  T : ℝ
  /-- The horizon is positive. -/
  T_pos : 0 < T
  /-- The velocity field on `[0,T]`. -/
  field : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3
  /-- The time derivative of the velocity. -/
  derivative : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3
  /-- `derivative` is the time derivative of `field`. -/
  time_derivative : SmoothTimeField.TimeDerivative T T_pos.le field derivative
  /-- The velocity is divergence free at every time. -/
  divergence : ∀ t x, divergence (field.field t) x = 0
  /-- The amplitude of the Gevrey sup bound on the velocity. -/
  B : ℝ
  /-- The radius of the Gevrey sup bound on the velocity. -/
  R : ℝ
  /-- The amplitude is nonnegative. -/
  B_nonneg : 0 ≤ B
  /-- The radius is positive. -/
  R_pos : 0 < R
  /-- The short-time condition `B R T ≤ 1/8`. -/
  small : B * R * T ≤ 1 / 8
  /-- The Gevrey sup bound `‖∂ⁿ field‖ ≤ B Rⁿ (n!)²`. -/
  bound : ∀ n,
    letI : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖field.jet n‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2

namespace Input

variable (I : Input)

/-- The flow displacement `X(t,x) − x`, as a smooth time field. -/
@[expose] def displacement : SmoothTimeField (Icc (0 : ℝ) I.T) ℝ^3 ℝ^3 :=
  displacementCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos I.small I.bound

/-- The material velocity `field(t, X(t,x))`, the time derivative of the displacement. -/
@[expose] def velocity : SmoothTimeField (Icc (0 : ℝ) I.T) ℝ^3 ℝ^3 :=
  I.field.compDisplacement I.displacement

/-- The material acceleration `∂ₜ field + (∇ field) field` evaluated along the flow. -/
@[expose] def acceleration : SmoothTimeField (Icc (0 : ℝ) I.T) ℝ^3 ℝ^3 :=
  accelerationCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos I.small I.bound
      I.derivative

/-- The displacement at `(t, x)` is `X(t, x) - x` for the forward flow `X` of the field. -/
@[simp] theorem displacement_apply (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    I.displacement.field t x=(flowData I.T I.T_pos.le I.field).forward t x-x := by rfl

/-- The velocity at `(t, x)` is the material velocity `velocityFamily` of the field. -/
@[simp] theorem velocity_apply (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    I.velocity.field t x=velocityFamily I.T I.T_pos.le I.field x t := by
  change I.field.field t (x+I.displacement.field t x)=_
  rw [I.displacement_apply]
  have he : x+((flowData I.T I.T_pos.le I.field).forward t x-x)=
      (flowData I.T I.T_pos.le I.field).forward t x := by abel
  rw [he]
  rfl

/-- The acceleration at `(t, x)` is the material acceleration `accelerationFamily` of the field. -/
@[simp] theorem acceleration_apply (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    I.acceleration.field t x=accelerationFamily I.T I.T_pos.le I.field I.derivative x t :=
  accelerationCoefficient_apply I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
    I.small I.bound I.derivative t x

/-- The displacement has the material velocity as time derivative. -/
theorem displacement_time : SmoothTimeField.TimeDerivative I.T I.T_pos.le
    I.displacement I.velocity := by
  intro t x
  have he : (fun s ↦ I.displacement.realField I.T I.T_pos.le s x)=
      extendPath I.T I.T_pos.le (displacementFamily I.T I.T_pos.le I.field x) := rfl
  rw [he,I.velocity_apply]
  exact displacementFamily_time_derivative I.T I.T_pos.le I.field x t

/-- The material velocity has the material acceleration as time derivative. -/
theorem velocity_time : SmoothTimeField.TimeDerivative I.T I.T_pos.le
    I.velocity I.acceleration := by
  intro t x
  have he : (fun s ↦ I.velocity.realField I.T I.T_pos.le s x)=
      extendPath I.T I.T_pos.le (velocityFamily I.T I.T_pos.le I.field x) := by
    funext s
    exact I.velocity_apply (projIcc 0 I.T I.T_pos.le s) x
  rw [he,I.acceleration_apply]
  exact velocityFamily_time_derivative I.T I.T_pos.le I.field I.derivative I.time_derivative x t

/-- The displacement vanishes at time zero. -/
theorem displacement_initial (x : ℝ^3) : I.displacement.field ⟨0,le_rfl,I.T_pos.le⟩ x=0 := by
  norm_num

/-- The flow of a divergence-free field preserves volume: `det(I + ∇(X − id)) = 1`. -/
private theorem displacement_det (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (I.displacement.field t : ℝ^3 → ℝ^3) x).det=1 := by
  rw [← I.displacement.derivativeField_eq t x]
  change ((deformationCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
    I.small I.bound).field t x).det=1
  rw [deformationCoefficient_apply]
  exact forward_det_one I.T I.T_pos.le I.field I.divergence t x

/-- The parent particle data of the flow at label scale `ell ∈ (0,1]`. -/
@[expose] def parent (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) : Parent where
  T := I.T
  T_pos := I.T_pos
  ell := ell
  ell_pos := hell
  ell_le_one := hell1
  displacement := I.displacement
  velocity := I.velocity
  acceleration := I.acceleration
  displacement_time := I.displacement_time
  velocity_time := I.velocity_time
  initial := I.displacement_initial
  determinant t x := by
    rw [Euler.PacketVolumeDivergence.operatorMatrix_det]
    exact I.displacement_det t (ell • x)

/-- The parent position map is the forward flow. -/
private theorem parent_position (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    (I.parent ell hell hell1).position t x=(flowData I.T I.T_pos.le I.field).forward t x := by
  change x+I.displacement.field t x=_
  rw [I.displacement_apply]
  abel

/-- The inverse particle map, given by the backward flow. -/
@[expose] def particleInverse (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    ParticleInverse (I.parent ell hell hell1) where
  field t x := (flowData I.T I.T_pos.le I.field).backward t x
  left_inverse t x := by
    erw [I.parent_position ell hell hell1]
    exact (flowData I.T I.T_pos.le I.field).backward_forward t x
  right_inverse t x := by
    erw [I.parent_position ell hell hell1]
    exact (flowData I.T I.T_pos.le I.field).forward_backward t x
  continuous := by
    have hc : Continuous (fun q : Icc (0 : ℝ) I.T × ℝ^3 ↦ ((q.1 : ℝ),q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (flowData I.T I.T_pos.le I.field).backward_joint_continuous.comp hc

/-- The parent velocity is the base field evaluated at the particle position. -/
theorem parent_velocity (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    (I.parent ell hell hell1).velocity.field t x=
      I.field.field t ((I.parent ell hell hell1).position t x) := by rfl

end Input

/-- The shortened horizon `min T (1/(8(1+BR)))`, on which `B R t ≤ 1/8`. -/
@[expose] def horizon (T B R : ℝ) : ℝ := min T (1/(8*(1+B*R)))

/-- The shortened horizon is positive. -/
theorem horizon_pos (T B R : ℝ) (hT : 0 < T) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 < horizon T B R := by cas

/-- The shortened horizon is at most `T`. -/
theorem horizon_le (T B R : ℝ) : horizon T B R ≤ T := min_le_left _ _

/-- On the shortened horizon the short-time condition `B R T ≤ 1/8` holds. -/
private theorem horizon_small (T B R : ℝ) (hT : 0 < T) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    B*R*horizon T B R ≤ 1/8 := by
  have hp := horizon_pos T B R hT hB hR
  have hd : 0 < 8*(1+B*R) := by positivity
  have he := (le_div_iff₀ hd).1 (min_le_right T (1/(8*(1+B*R))))
  change horizon T B R*(8*(1+B*R)) ≤ 1 at he
  nlinarith

/-- The flow input obtained by restricting a smooth divergence-free velocity on `[0,T]` with
Gevrey bounds to the shortened horizon `horizon T B R`. -/
@[expose] def ofInterval (T : ℝ) (hT : 0 < T)
    (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
    (htime : SmoothTimeField.TimeDerivative T hT.le A A₁)
    (hdiv : ∀ t x, divergence (A.field t) x = 0)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∀ n,
      letI : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance
      ‖A.jet n‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2) : Input where
  T := horizon T B R
  T_pos := horizon_pos T B R hT hB hR.le
  field := A.compTime (initialInclusion T (horizon T B R) (horizon_le T B R))
  derivative := A₁.compTime (initialInclusion T (horizon T B R) (horizon_le T B R))
  time_derivative := by
    exact htime.restrictInitial (horizon_pos T B R hT hB hR.le).le (horizon_le T B R)
  divergence t x := hdiv (initialInclusion T (horizon T B R) (horizon_le T B R) t) x
  B := B
  R := R
  B_nonneg := hB
  R_pos := hR
  small := by exact horizon_small T B R hT hB hR.le
  bound n := (A.compTime_jet_norm _ n).trans (hb n)

end Euler.BaseParent
