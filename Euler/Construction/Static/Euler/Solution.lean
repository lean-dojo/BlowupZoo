/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Correction
public import Euler.Construction.Physical.ConstantGraph
public import Euler.Scaling.EulerTimeRescaling
import Euler.Packets.Field.Bounds.GraphBounds

/-!
# The local Euler solution of a static datum

Undoing the amplitude by the time rescaling `t ↦ t/ε`, `v ↦ ε⁻¹ v`, `p ↦ ε⁻² p` turns the exact
lifted solution of `exactPacket` into a classical Euler solution `localVelocity`, `localPressure` on
`[0, ε] × ℝ³` whose initial velocity is `u` itself. The momentum equation holds on the open time
interval, the velocity stays divergence free, and `localForce` is the pressure gradient. For each
time the velocity is a smooth `L²` field whose jets are continuous in time. This is the local
existence step of §5.1.

## Main definitions

* `localVelocity`: the rescaled velocity `(t, x) ↦ ε⁻¹ v(t/ε, x)` of the exact solution
* `localPressure`: the rescaled pressure `(t, x) ↦ ε⁻² p(t/ε, x)` of the exact solution
* `localForce`: the rescaled pressure force `ε⁻² ∇p(t/ε, x)`
* `localField`: the local velocity at time `t` as a smooth `L²` field

## Main statements

* `localVelocity_initial`: the local velocity starts at `u`
* `localMomentum`: the local velocity and pressure satisfy the Euler momentum equation for
  `0 < t < ε`
* `localVelocity_differentiableAt`: the local velocity is jointly differentiable at interior times
* `localVelocity_divergence`: the local velocity is divergence free at every time
* `localForce_joint_continuous`: the local pressure force is jointly continuous
* `localPressure_gradient`: the spatial gradient of the local pressure is the local force
* `localPressure_smooth`: at each time the local pressure is smooth in space
* `localField_jetLp_continuous`: every `L²` jet of the local velocity field is continuous in time
-/

public section

noncomputable section

namespace Euler.Static

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  Euler.LiftedGradientSpace Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.SobolevPointEvaluation Euler.Lagrangian
open scoped ContDiff Gradient

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The rescaled velocity `(t, x) ↦ ε⁻¹ v(t/ε, x)` of the exact solution. -/
@[expose] def localVelocity : ℝ × ℝ^3 → ℝ^3 :=
  Euler.TimeRescaling.velocity (amplitude P C R hC hR)
    (Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv))

/-- The rescaled pressure `(t, x) ↦ ε⁻² p(t/ε, x)` of the exact solution. -/
def localPressure : ℝ × ℝ^3 → ℝ :=
  Euler.TimeRescaling.pressure (amplitude P C R hC hR)
    (Euler.Constant.pressure (exactPacket P u C R hC hR hu hdiv))

/-- The rescaled pressure force `ε⁻² ∇p(t/ε, x)`. -/
@[expose] def localForce (q : ℝ × ℝ^3) : ℝ^3 :=
  ((amplitude P C R hC hR)⁻¹)^2 •
    Euler.Constant.force (exactPacket P u C R hC hR hu hdiv)
      (Euler.TimeRescaling.coordinates (amplitude P C R hC hR) q)

/-- The unit-time exact velocity starts at `ε u`. -/
theorem unit_initial (x : ℝ^3) :
    Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv) (0,x) =
      amplitude P C R hC hR • u.field x := by
  have hh := congrArg (pointEvaluation P (x,(0 : AddCircle P)))
    (exactPacket_initial P u C R hC hR hu hdiv 3)
  change (exactPacket P u C R hC hR hu hdiv).velocity.pointField
      ⟨0,le_rfl,by norm_num⟩ (x,0) =
    ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR)).toFieldTower.pointField
      ⟨0,le_rfl,by norm_num⟩ (x,0) at hh
  have hr :=
    ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR)).toFieldTower_pointField_raw
    ⟨0,le_rfl,by norm_num⟩ x 0
  change _ = amplitude P C R hC hR • u.field x at hr
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,by norm_num⟩
  simpa only [Euler.Constant.velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,
    projIcc_of_mem zero_le_one h0,coveringMap,AddCircle.coe_zero] using hh.trans hr

/-- The local velocity starts at `u`. -/
theorem localVelocity_initial (x : ℝ^3) :
    localVelocity P u C R hC hR hu hdiv (0,x)=u.field x := by
  change (amplitude P C R hC hR)⁻¹ •
    Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv)
      (Euler.TimeRescaling.coordinates (amplitude P C R hC hR) (0,x)) = _
  rw [Euler.TimeRescaling.coordinates_apply,mul_zero,unit_initial,smul_smul,
    inv_mul_cancel₀ (amplitude_pos P C R hC hR).ne',one_smul]

/-- The local velocity and pressure satisfy the Euler momentum equation for `0 < t < ε`. -/
theorem localMomentum (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    momentumResidual (localVelocity P u C R hC hR hu hdiv)
      (localPressure P u C R hC hR hu hdiv) (t,x)=0 := by
  have hs := Euler.TimeRescaling.scaled_time_interior (amplitude P C R hC hR)
    (amplitude_pos P C R hC hR) t ht
  exact Euler.TimeRescaling.momentumResidual_zero (amplitude P C R hC hR) _ _ (t,x)
    (Euler.Constant.velocity_hasFDerivAt
        (exactPacket P u C R hC hR hu hdiv) _ hs x).differentiableAt
    ((Euler.Constant.pressure_smooth (exactPacket P u C R hC hR hu hdiv) _).differentiable
        (by simp) x)
    (Euler.Constant.momentum (exactPacket P u C R hC hR hu hdiv) _ hs x)

/-- The local velocity is jointly differentiable at interior times. -/
theorem localVelocity_differentiableAt (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    DifferentiableAt ℝ (localVelocity P u C R hC hR hu hdiv) (t,x) := by
  have hs := Euler.TimeRescaling.scaled_time_interior (amplitude P C R hC hR)
    (amplitude_pos P C R hC hR) t ht
  exact (Euler.TimeRescaling.velocity_hasFDerivAt (amplitude P C R hC hR) _ (t,x)
    (Euler.Constant.velocity_hasFDerivAt
        (exactPacket P u C R hC hR hu hdiv) _ hs x).differentiableAt).differentiableAt

/-- The local velocity is divergence free at every time. -/
theorem localVelocity_divergence (t : ℝ) (x : ℝ^3) :
    divergence (fun y ↦ localVelocity P u C R hC hR hu hdiv (t,y)) x=0 := by
  rw [divergence_eq_coordinate_sum]
  have hd := Euler.TimeRescaling.spatial_derivative (amplitude P C R hC hR)
    (Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv)) t x
    ((Euler.Constant.velocity_smooth (exactPacket P u C R hC hR hu hdiv) _).differentiable
        (by simp) x)
  change (∑ i : Fin 3, (fderiv ℝ (fun y ↦ Euler.TimeRescaling.velocity (amplitude P C R hC hR)
    (Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv)) (t,y)) x
      (EuclideanSpace.single i 1)) i)=0
  rw [hd]
  simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,
    ← divergence_eq_coordinate_sum]
  erw [Euler.Constant.velocity_divergence,mul_zero]

/-- The local pressure force is jointly continuous. -/
theorem localForce_joint_continuous : Continuous (localForce P u C R hC hR hu hdiv) := by
  change Continuous (fun q ↦ ((amplitude P C R hC hR)⁻¹)^2 •
    Euler.Constant.force (exactPacket P u C R hC hR hu hdiv)
      (Euler.TimeRescaling.coordinates (amplitude P C R hC hR) q))
  exact ((Euler.Constant.force_joint_continuous (exactPacket P u C R hC hR hu hdiv)).comp
    (Euler.TimeRescaling.coordinates (E := ℝ^3) (amplitude P C R hC hR)).continuous).const_smul
      (((amplitude P C R hC hR)⁻¹)^2)

/-- The spatial gradient of the local pressure is the local force. -/
theorem localPressure_gradient (t : ℝ) (x : ℝ^3) :
    ∇ (fun y ↦ localPressure P u C R hC hR hu hdiv (t,y)) x =
      localForce P u C R hC hR hu hdiv (t,x) := by
  have h := Euler.TimeRescaling.pressure_gradient (amplitude P C R hC hR)
    (Euler.Constant.pressure (exactPacket P u C R hC hR hu hdiv)) (t,x)
    ((Euler.Constant.pressure_smooth (exactPacket P u C R hC hR hu hdiv) _).differentiable
        (by simp) x)
  erw [Euler.Constant.pressure_gradient] at h
  exact h

/-- At each time the local pressure is smooth in space. -/
theorem localPressure_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ localPressure P u C R hC hR hu hdiv (t,x)) := by
  change ContDiff ℝ ∞ (fun x ↦ ((amplitude P C R hC hR)⁻¹)^2 •
    Euler.Constant.pressure (exactPacket P u C R hC hR hu hdiv) ((amplitude P C R hC hR)⁻¹*t,x))
  exact (Euler.Constant.pressure_smooth (exactPacket P u C R hC hR hu hdiv) _).const_smul _

/-- The local velocity at time `t` as a smooth `L²` field. -/
@[expose] def localField (t : Icc (0 : ℝ) (amplitude P C R hC hR)) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.mapField ((amplitude P C R hC hR)⁻¹ • ContinuousLinearMap.id ℝ ℝ^3)
    (Euler.Constant.field (exactPacket P u C R hC hR hu hdiv)
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t))

/-- `localField` evaluates to the local velocity. -/
theorem localField_apply (t : Icc (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    (localField P u C R hC hR hu hdiv t).field x=localVelocity P u C R hC hR hu hdiv (t,x) := by
  change (amplitude P C R hC hR)⁻¹ •
    (Euler.Constant.field (exactPacket P u C R hC hR hu hdiv) _).field x = _
  erw [Euler.Constant.field_apply]
  change (amplitude P C R hC hR)⁻¹ • Euler.Constant.velocity
      (exactPacket P u C R hC hR hu hdiv) ((t : ℝ)/amplitude P C R hC hR,x) =
    (amplitude P C R hC hR)⁻¹ • Euler.Constant.velocity
      (exactPacket P u C R hC hR hu hdiv) ((amplitude P C R hC hR)⁻¹*(t : ℝ),x)
  rw [div_eq_mul_inv,mul_comm (t : ℝ)]

/-- Every `L²` jet of the local velocity field is continuous in time. -/
theorem localField_jetLp_continuous (n : ℕ) :
    Continuous (fun t ↦ (localField P u C R hC hR hu hdiv t).jetLp n) :=
  SmoothL2Field.continuous_jetLp_mapField _ _
    (fun n ↦ (Euler.Constant.field_jetLp_continuous (exactPacket P u C R hC hR hu hdiv) n).comp
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR)
          (amplitude_pos P C R hC hR)).continuous) n

end Euler.Static
