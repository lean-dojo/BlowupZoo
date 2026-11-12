/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Flow.Lagrangian
public import Euler.Correction.Equation.Data.ConstantData
public import Euler.Analysis.Cylinder.Lifted.Exact.GraphPressure
public import Euler.Analysis.Fields.Tower.Physical.Continuity

/-!
# The zero-angle slice of an exact lifted packet solves Euler

An exact lifted packet lives on `ℝ³ × ℝ`, with a periodic angle variable. With spatial scale one,
its restriction to angle `0` gives a velocity `u(t,x)`, a force `F(t,x)` and a scalar pressure
`p(t,x)`, the normalized graph potential with `p(t,0) = 0` and `∇p = F`. This slice is divergence
free and has zero momentum residual, so it solves the three-dimensional Euler equations on `(0,T)`.
At each time the slice is a smooth L² field whose jets are the physical tensor paths of the packet,
continuous in time.

## Main definitions

* `inclusion`: the inclusion `(t,x) ↦ (t,(x,0))` of space-time into lifted space-time at angle `0`
* `velocity`: the zero-angle velocity `u(t,x)` of the lifted packet
* `pressure`: the pressure: the normalized graph potential of the packet with spatial scale `1`
* `force`: the zero-angle pressure force `F(t,x)` of the lifted packet
* `field`: the slice velocity at time `t` as a smooth L² field

## Main results

* `force_joint_continuous`: the slice force is jointly continuous in `(t,x)`
* `pressure_smooth`: at each time the pressure is smooth in space
* `pressure_gradient`: the pressure gradient is the slice force
* `velocity_divergence`: the slice velocity is divergence free
* `momentum`: on `(0,T)` the slice satisfies the Euler momentum equation
* `field_jetLp`: the `n`-jet of the L² field is the physical tensor path of the packet
* `field_jetLp_continuous`: each jet of the L² field is continuous in time
* `velocity_smooth`: at each time the slice velocity is smooth in space

## Implementation notes

The `private local instance` declarations fix the normed structures on `ℝ^3` and `LiftTangent` to
speed up elaboration.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.Constant

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  Euler.LiftedGradientSpace Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.ConstantCorrection Euler.MetricTransport Euler.GraphPressurePotential Euler.Lagrangian
  EulerLpTranslation
open scoped ContDiff Gradient

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance : NormedAddCommGroup LiftTangent := inferInstance
private local instance : NormedSpace ℝ LiftTangent := inferInstance

/-- The inclusion `(t,x) ↦ (t,(x,0))` of space-time into lifted space-time at angle `0`. -/
def inclusion : (ℝ × ℝ^3) →L[ℝ] (ℝ × LiftTangent) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inl ℝ ℝ^3 ℝ)

@[simp] private theorem inclusion_apply (t : ℝ) (x : ℝ^3) : inclusion (t,x)=(t,(x,0)) := rfl

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T} {F R : FieldTower P T}
  {B : Budget P hT (data P F R)} (S : ExactLiftedPacket P hT (data P F R) B)

/-- The zero-angle velocity `u(t,x)` of the lifted packet. -/
@[expose] def velocity (q : ℝ × ℝ^3) : ℝ^3 := S.rawVelocity (q.1,(q.2,0))
/-- The pressure: the normalized graph potential of the packet with spatial scale `1`. -/
def pressure (q : ℝ × ℝ^3) : ℝ := S.rawGraphPotential 1 q
/-- The zero-angle pressure force `F(t,x)` of the lifted packet. -/
@[expose] def force (q : ℝ × ℝ^3) : ℝ^3 := S.rawPressure (q.1,(q.2,0))

/-- On `(0,T)`, the derivative of the slice velocity is the lifted derivative restricted by
`inclusion`. -/
theorem velocity_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ^3) :
    HasFDerivAt (velocity S)
      ((fderiv ℝ S.rawVelocity (t,(x,0))).comp inclusion) (t,x) := by
  have hu := (S.rawVelocity_hasFDerivAt t ht (x,0)).differentiableAt.hasFDerivAt
  have hi : HasFDerivAt (inclusion : ℝ × ℝ^3 → ℝ × LiftTangent) inclusion (t,x) :=
    inclusion.hasFDerivAt
  exact hu.comp (t,x) hi

/-- The slice force is jointly continuous in `(t,x)`. -/
theorem force_joint_continuous : Continuous (force S) := by
  have hc : Continuous (projIcc 0 T hT.le) := continuous_projIcc
  change Continuous (fun q : ℝ × ℝ^3 ↦ S.pressure.pointField
    (projIcc 0 T hT.le q.1) (coveringMap P (q.2,0)))
  exact S.pressure.pointField_joint_continuous.comp
    ((hc.comp continuous_fst).prodMk
      ((Euler.LiftedGradientSpace.coveringMap_isOpenQuotient P).continuous.comp
        (continuous_snd.prodMk continuous_const)))

/-- At each time the pressure is smooth in space. -/
theorem pressure_smooth (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ pressure S (t,x)) :=
  S.rawGraphPotential_smooth 1 (by norm_num [data]) t

/-- The pressure gradient is the slice force. -/
theorem pressure_gradient (t : ℝ) (x : ℝ^3) :
    ∇ (fun y ↦ pressure S (t,y)) x=force S (t,x) := by
  have h := S.rawGraphPotential_gradient 1 (by norm_num [data]) t x
  simpa only [data,pressure,force,one_smul,inner_zero_left,mul_zero] using h

/-- The slice velocity is divergence free. -/
theorem velocity_divergence (t : ℝ) (x : ℝ^3) :
    divergence (fun y ↦ velocity S (t,y)) x=0 := by
  rw [divergence_eq_coordinate_sum]
  have h := S.graphVelocity_divergence 1 (by norm_num [data]) (projIcc 0 T hT.le t) x
  simpa only [velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,
    cylinderGraph,coveringMap,data,inner_zero_left,mul_zero] using h

/-- On `(0,T)` the slice satisfies the Euler momentum equation. -/
theorem momentum (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ^3) :
    momentumResidual (velocity S) (pressure S) (t,x)=0 := by
  unfold momentumResidual
  rw [(velocity_hasFDerivAt S t ht x).fderiv,comp_apply,inclusion_apply,pressure_gradient]
  have h := S.raw_normalized_equation t ht (x,0)
  simp only [data,tower,coefficient,zero_apply,smul_zero,Finset.sum_const_zero,
    add_zero,transportDirection,one_smul,inner_zero_left,id_apply] at h
  have hd : (1,(velocity S (t,x),0)) =
      ((1,0) : ℝ × LiftTangent)+(0,(velocity S (t,x),0)) := by simp
  rw [hd,map_add]
  exact h

/-- The slice velocity at time `t` as a smooth L² field. -/
@[expose] def field (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 where
  field := S.velocity.physicalPointField 1 0 t
  smooth := S.velocity.physicalPointField_smooth 1 0 t
  integrable n := S.velocity.physicalTensor_memLp 1 0 n t

/-- The L² field at time `t` is the slice velocity. -/
theorem field_apply (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (field S t).field x=velocity S (t,x) := by
  simp only [field,FieldTower.physicalPointField,Euler.CylinderPhysicalTensor.physicalField,
    velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,cylinderGraph,
    coveringMap,projIcc_of_mem hT.le t.property,inner_zero_left,mul_zero]

/-- The `n`-jet of the L² field is the physical tensor path of the packet. -/
theorem field_jetLp (n : ℕ) (t : Icc (0 : ℝ) T) :
    (field S t).jetLp n=S.velocity.physicalTensorPath 1 0 n t := by rfl

/-- Each jet of the L² field is continuous in time. -/
theorem field_jetLp_continuous (n : ℕ) : Continuous (fun t ↦ (field S t).jetLp n) := by
  simp only [field_jetLp]
  exact (S.velocity.physicalTensorPath 1 0 n).continuous

/-- At each time the slice velocity is smooth in space. -/
theorem velocity_smooth (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ velocity S (t,x)) := by
  have h := S.velocity.physicalPointField_smooth 1 0 (projIcc 0 T hT.le t)
  change ContDiff ℝ ∞
      (fun x ↦ S.velocity.pointField (projIcc 0 T hT.le t) (cylinderGraph P 1 0 x)) at h
  simpa only [cylinderGraph,inner_zero_left,mul_zero,velocity,ExactLiftedPacket.rawVelocity,
    FieldTower.rawField,coveringMap] using h

end Euler.Constant
