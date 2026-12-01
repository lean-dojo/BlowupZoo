/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Data.CylinderFields

public import Euler.Original.Transverse.Packets.Joined.Fields.Paths
import Euler.Analysis.Cylinder.Cover.Descent.SliceRepresentatives
public import Euler.Transverse.Packets.Pressure.Gradient.Basic
public import Euler.Original.Transverse.Packets.History.Pressure

/-!
# The joined field as a cylinder path

All raw fields are continuous representatives of the constructed `L²` paths. Restricting them
recovers the history and forward solutions.

## Main definitions

* `Euler.TransversePacketJoin.vector`, `Euler.TransversePacketJoin.vectorDerivative`,
  `Euler.TransversePacketJoin.scalar`: the joined `A`, `A_t` and `π`.
* `Euler.TransversePacketJoin.vectorField`, `Euler.TransversePacketJoin.vectorDerivativeField`,
  `Euler.TransversePacketJoin.scalarGradientField`: the cylinder fields of `A`, `A_t` and `dπ`.

## Main results

* `Euler.TransversePacketJoin.vector_left`, `Euler.TransversePacketJoin.scalar_left`: agreement
  with the history on `[0, τ]`.
* `Euler.TransversePacketJoin.vector_right`, `Euler.TransversePacketJoin.scalar_right`: agreement
  with the forward solution on `[τ, T]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.CylinderSmoothOrbit Euler.CylinderScalarPrimitive
  Euler.PacketProfileRecursion Euler.TransversePacketProvider Euler.PacketCylinderField
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The velocity field `A`. -/
@[expose] def vector : VectorField := fun z ↦
  pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative `A_t`. -/
@[expose] def vectorDerivative : VectorField := fun z ↦
  pointField P (derivativePath τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The pressure `π`. -/
@[expose] def scalar : ScalarField := fun z ↦
  scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The velocity `A` as a cylinder field. -/
@[expose] def vectorField : Field P D.T (vector τ hτ hτT B G) where
  path := velocityPath τ hτ hτT B G
  orbit := velocityPath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vector,Data.clamp_coe]

/-- `A_t` as a cylinder field. -/
@[expose] def vectorDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B G) where
  path := derivativePath τ hτ hτT B G
  orbit := derivativePath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vectorDerivative,Data.clamp_coe]

/-- The velocity `A` as a cylinder field is differentiable in time on the closed interval, with
the matching derivative path. -/
theorem vectorField_time : TimeDerivative D.T_pos.le (vectorField τ hτ hτT B G)
    (vectorDerivativeField τ hτ hτT B G) := velocityPath_time τ hτ hτT B G

/-- The joined scalar field is the pointwise field of the pressure path. -/
theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
        t (x,(θ : AddCircle P)) := by simp only [scalar,Data.clamp_coe]

/-- The pressure gradient `dπ` as a cylinder field. -/
@[expose] def scalarGradientField : Field P D.T (pressureGradient (scalar τ hτ hτT B G)) :=
  Euler.PacketCylinderField.scalarGradientField (scalar τ hτ hτT B G)
    (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (scalar_eq_pointField τ hτ hτT B G)

/-- On the history interval `[0, τ]`, the velocity field `A` agrees with its history-interval
value. -/
theorem vector_left (t : Icc (0 : ℝ) τ) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      B.field (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (pastVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) tg t (velocityPath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

/-- On the history interval `[0, τ]`, the time derivative `A_t` agrees with its history-interval
value. -/
theorem vectorDerivative_left (t : Icc (0 : ℝ) τ) (x : ℝ^3) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      B.derivativeField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (pastDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) tg t (derivativePath_left τ hτ hτT B G t))
        (x, (θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

/-- On the history interval `[0, τ]`, the pressure `π` agrees with its history-interval value. -/
theorem scalar_left (t : Icc (0 : ℝ) τ) (x : ℝ^3) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      B.pressureField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (pastPressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) tg t (pressurePath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (congrFun (B.pressureField_eq_scalarPointField
    (G.initial τ hτ hτT.le) t) (x,(θ : AddCircle P))).symm

/-- On the forward interval `[τ, T]`, the velocity field `A` agrees with its forward-interval
value. -/
theorem vector_right (t : Icc τ D.T) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vector (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (futureVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (futureVelocity_orbit τ hτ hτT B G) tg tf (velocityPath_right τ hτ hτT B G t))
        (x, (θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans
      (((G.tail τ hτ.le hτT).vectorField (forwardInitial τ hτ hτT B G)).raw_eq tf x θ).symm

/-- On the forward interval `[τ, T]`, the time derivative `A_t` agrees with its forward-interval
value. -/
theorem vectorDerivative_right (t : Icc τ D.T) (x : ℝ^3) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vectorDerivative (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (futureDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (futureDerivative_orbit τ hτ hτT B G) tg tf (derivativePath_right τ hτ hτT B G t))
        (x, (θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans
      (((G.tail τ hτ.le hτT).vectorDerivativeField (forwardInitial τ hτ hτT B G)).raw_eq tf x
        θ).symm

/-- On the forward interval `[τ, T]`, the pressure `π` agrees with its forward-interval value. -/
theorem scalar_right (t : Icc τ D.T) (x : ℝ^3) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (futurePressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (futurePressure_orbit τ hτ hτT B G) tg tf (pressurePath_right τ hτ hτT B G t))
        (x, (θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans
      ((G.tail τ hτ.le hτT).scalar_eq_pointField (forwardInitial τ hτ hτT B G) tf x θ).symm

end Euler.TransversePacketJoin
