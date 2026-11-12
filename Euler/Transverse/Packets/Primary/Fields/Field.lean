/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
import Euler.Analysis.Cylinder.Angle.Average.Time
import Euler.Analysis.Cylinder.Support.Raw

import Euler.Transverse.Packets.Primary.Fields.Equation
public import Euler.Transverse.Packets.Primary.Fields.Parity
import Euler.Packets.Cylinder.Gradient.Basic
import Euler.Packets.Cylinder.Parity.Basic

/-!
# Raw fields of the primary solution

The primary solution on the history and forward intervals has continuous raw fields, with time
derivative, support, zero angle mean and the constraint `m · A = 0`.

## Main definitions

* `Euler.TransversePacketPrimary.vector`, `Euler.TransversePacketPrimary.vectorDerivative`,
  `Euler.TransversePacketPrimary.scalar`: the primary `A`, `A_t` and `π`.
* `Euler.TransversePacketPrimary.vectorField`,
  `Euler.TransversePacketPrimary.vectorDerivativeField`,
  `Euler.TransversePacketPrimary.scalarGradientField`: the cylinder fields of `A`, `A_t` and `dπ`.

## Main results

* `Euler.TransversePacketPrimary.vector_tangent`: `m · A = 0`.
* `Euler.TransversePacketPrimary.vector_mean_zero`: `A` has zero angle mean.
* `Euler.TransversePacketPrimary.vector_odd`: `A` is odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderSmoothOrbit Euler.CylinderScalarPrimitive
  Euler.CylinderAngleAverage Euler.PacketProfileRecursion Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.MetricTransport Euler.CylinderFieldReflection
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The velocity field `A`. -/
@[expose] def vector : VectorField := fun z ↦
  pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative `A_t`. -/
@[expose] def vectorDerivative : VectorField := fun z ↦
  pointField P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The pressure `π`. -/
@[expose] def scalar : ScalarField := fun z ↦
  scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The velocity `A` as a cylinder field. -/
@[expose] def vectorField : Field P D.T (vector τ hτ hτT B Y) where
  path := velocityPath τ hτ hτT B Y
  orbit := velocityPath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [vector,Data.clamp_coe]

/-- `A_t` as a cylinder field. -/
@[expose] def vectorDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B Y) where
  path := derivativePath τ hτ hτT B Y
  orbit := derivativePath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [vectorDerivative,Data.clamp_coe]

/-- The velocity `A` as a cylinder field is differentiable in time on the closed interval, with
the matching derivative path. -/
theorem vectorField_time : TimeDerivative D.T_pos.le (vectorField τ hτ hτT B Y)
    (vectorDerivativeField τ hτ hτT B Y) := velocityPath_time τ hτ hτT B Y

/-- The velocity field `A` is differentiable in time on the closed interval. -/
theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ vector τ hτ hτT B Y (s,(x,θ)))
      (vectorDerivative τ hτ hτT B Y (t,(x,θ))) (Icc (0 : ℝ) D.T) t :=
  (vectorField τ hτ hτT B Y).raw_hasDerivWithinAt D.T_pos.le
    (vectorDerivativeField τ hτ hτT B Y) (vectorField_time τ hτ hτT B Y) t x θ

/-- The scalar field is the pointwise field of the primary pressure path. -/
theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    scalar τ hτ hτT B Y (t,(x,θ)) =
      scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
        t (x,(θ : AddCircle P)) := by simp only [scalar,Data.clamp_coe]

/-- The pressure gradient `dπ` as a cylinder field. -/
@[expose] def scalarGradientField : Field P D.T (pressureGradient (scalar τ hτ hτT B Y)) :=
  Euler.PacketCylinderField.scalarGradientField (scalar τ hτ hτT B Y)
    (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (scalar_eq_pointField τ hτ hτT B Y)

/-- The pressure `π` is smooth. -/
theorem scalar_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ scalar τ hτ hτT B Y (t,y)) :=
  coverField_contDiff P _ (scalarPointField_smooth P (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (D.clamp t))

/-- The velocity field `A` vanishes outside the spatial support of the data. -/
theorem vector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    vector τ hτ hτT B Y (t,(x,θ)) = 0 := by
  change pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (velocityPath_supported τ hτ hτT B Y (D.clamp t)) (x,(θ : AddCircle P)) hx

/-- The velocity field `A` has zero angle mean. -/
theorem vector_mean_zero (t : ℝ) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, vector τ hτ hτT B Y (t,(x,θ))) = 0 :=
  (pointField_mean_zero_iff P (velocityPath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) (D.clamp t)).mp
      (velocityPath_mean_zero τ hτ hτT B Y (D.clamp t)) x

/-- The velocity field `A` is periodic in the angle with period `P`. -/
theorem vector_periodic (t : ℝ) (x : ℝ^3) :
    Function.Periodic (fun θ ↦ vector τ hτ hτT B Y (t,(x,θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

/-- The velocity field `A` is orthogonal to the moving normal `m`. -/
theorem vector_tangent (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),vector τ hτ hτT B Y (t,(x,θ))⟫_ℝ = 0 := by
  have hae : (fun z : LiftDomain P ↦ ⟪D.normal.field t z.1,
      pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t z⟫_ℝ)
      =ᵐ[liftMeasure P] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [tangent_ae τ hτ hτT B Y t,
      pointField_ae P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t]
      with z hz hv
    rwa [hv] at hz
  have hm : Continuous (fun z : LiftDomain P ↦ D.normal.field t z.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  have hv := smoothField_continuous P _
    (pointField_smooth P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t)
  have he := congrFun (Measure.eq_of_ae_eq hae (hm.inner hv) continuous_const) (x,(θ : AddCircle P))
  simpa only [vector,Data.normalField,Data.clamp_coe] using he

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hSym hF hM hH hY

/-- The velocity field `A` is odd under the joint spatial and angular reflection. -/
theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B Y (t,(-x,-θ)) = -vector τ hτ hτT B Y (t,(x,θ)) :=
  (vectorField τ hτ hτT B Y).raw_odd_of_reflection_neg t
    (velocityPath_reflection_neg τ hτ hτT B Y hSym hF hM hH hY t) x θ

end Euler.TransversePacketPrimary
