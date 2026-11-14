/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Forcing
import Euler.Analysis.Cylinder.Angle.Average.Time

/-!
# The forward operator on raw packet fields

The velocity and normalized pressure come from the constructed supported cylinder solution of
(3.30), and the deformation data discharge the frame hypotheses. The forward interval carries
prescribed initial coordinates. The zero initial datum gives the forced operator used when
`t0 = 0`.

## Main definitions

* `Forcing.vector`, `Forcing.vectorDerivative`, `Forcing.scalar`: the forward `A`, `A_t` and `π`.

## Main results

* `Forcing.equation`: the forward field and pressure satisfy the transverse equation.
* `Forcing.vector_tangent`, `Forcing.vector_mean_zero`: `m · A = 0` and zero angle mean.
* `Forcing.vector_zero_outside`, `Forcing.scalar_zero_outside`: support of `A` and `π`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LpCylinderPaths
  Euler.CylinderAngleAverage Euler.SourceCylinderClassical Euler.PacketProfileRecursion
  Euler.MetricTransport
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The velocity field `A`. -/
@[expose] def vector : VectorField := fun z ↦
  field P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative `A_t`. -/
@[expose] def vectorDerivative : VectorField := fun z ↦
  derivativeField P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The pressure `π`. -/
@[expose] def scalar : ScalarField := fun z ↦
  pressureField P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The velocity field `A` is differentiable in time on the closed interval. -/
theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivWithinAt (fun r ↦ G.vector I (r,(x,θ))) (G.vectorDerivative I (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t := by
  have h := field_hasDerivWithinAt P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.frame_derivative t (x,(θ : AddCircle P))
  simpa only [vector,vectorDerivative,Data.clamp,projIcc_of_mem D.T_pos.le t.property] using h

/-- The forward field and its angular pressure satisfy the transverse equation (3.29). -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.vectorDerivative I (t,(x,θ))+D.strain (t,(x,θ)) (G.vector I (t,(x,θ)))+
      deriv (fun s : ℝ ↦ G.scalar I (t,(x,s))) θ • D.normalField (t,(x,θ)) = raw (t,(x,θ)) := by
  have h :=
      field_pressure_equation P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero D.frame_tangent D.frame_range D.frame_strain t x θ
  rw [← G.raw_eq t x θ] at h
  simpa only [vector,vectorDerivative,scalar,Data.strain,Data.normalField,Data.clamp_coe] using h

/-- The velocity field `A` is orthogonal to the moving normal `m`. -/
theorem vector_tangent (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),G.vector I (t,(x,θ))⟫_ℝ = 0 :=
  field_tangent P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.normal D.frame_tangent (D.clamp t) (x,(θ : AddCircle P))

/-- The velocity field `A` has zero angle mean. -/
theorem vector_mean_zero (t : ℝ) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, G.vector I (t,(x,θ))) = 0 := by
  have hz := Euler.SourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.mean_zero I.mean_zero (D.clamp t)
  exact (pointField_mean_zero_iff P
    (includePath P D.support D.support_measurable (G.velocityPath I))
    (G.velocityPath_orbit I) (D.clamp t)).mp hz x

/-- The velocity field `A` is smooth in space at each time. -/
theorem vector_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ G.vector I (t,y)) := by
  have h := field_smooth P D.support D.support_measurable D.support_compact D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
      G.path_orbit I.orbit (D.clamp t) 0
  convert h using 1
  funext y; simp only [vector,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add]

/-- The pressure `π` is smooth in space at each time. -/
theorem scalar_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ G.scalar I (t,y)) := by
  have h := pressureField_smooth P D.support D.support_measurable D.support_compact D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
      G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
      G.mean_zero I.mean_zero (D.clamp t) 0
  convert h using 1
  funext y; simp only [scalar,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add]

/-- The velocity field `A` vanishes outside the spatial support of the data. -/
theorem vector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    G.vector I (t,(x,θ)) = 0 := by
  by_contra h
  exact hx (field_tsupport_subset P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp t) (subset_closure h))

/-- The pressure `π` vanishes outside the spatial support of the data. -/
theorem scalar_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    G.scalar I (t,(x,θ)) = 0 :=
  pressureField_zero_outside P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero (D.clamp t) x hx θ

/-- The velocity field `A` is periodic in the angle with period `P`. -/
theorem vector_periodic (t : ℝ)
    (x : ℝ^3) : Function.Periodic (fun θ ↦ G.vector I (t, (x, θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

end Forcing

end Euler.TransversePacketProvider
