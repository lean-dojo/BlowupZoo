/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Gradient.Basic
public import Euler.Transverse.Packets.Provider

/-!
# The pressure gradient for the next grade

The normalized pressure `π` of (3.29) supplies the pressure gradient `dπ` used at the next
grade.

## Main definitions

* `Forcing.scalarGradientField`: the pressure gradient `dπ` as a cylinder field.

## Main results

* `Forcing.scalar_eq_pointField`: the pressure is the pointwise field of the pressure path.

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

open Set Euler.CylinderScalarPrimitive Euler.PacketProfileRecursion Euler.PacketCylinderField

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The scalar field is the pointwise field of the pressure path. -/
theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.scalar I (t,(x,θ)) =
      scalarPointField P (G.pressurePath I) (G.pressurePath_orbit I) t (x,(θ : AddCircle P)) := by
  simpa only [scalar,Data.clamp_coe] using congrFun
    (Euler.SourceCylinderClassical.pressureField_eq_pointField P D.support D.support_measurable
      D.support_compact D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value G.path_orbit I.orbit D.M D.normal D.normalLower
      D.normalLower_pos D.normal_lower G.mean_zero I.mean_zero t) (x,(θ : AddCircle P))

/-- The pressure gradient `dπ` of the constructed pressure, as a cylinder field; it is the
known-force pressure term at the next grade. -/
@[expose] def scalarGradientField : Field P D.T (pressureGradient (G.scalar I)) :=
  Euler.PacketCylinderField.scalarGradientField (G.scalar I) (G.pressurePath I)
    (G.pressurePath_orbit I) (G.scalar_eq_pointField I)

end Forcing

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField)
  (h : Nonempty (Forcing P D raw))

end Euler.TransversePacketProvider
