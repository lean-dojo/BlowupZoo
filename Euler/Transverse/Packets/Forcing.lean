/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Data.Basic
public import Euler.Transverse.Source.Cylinder.Pressure.Regularity
public import Euler.Packets.Profile.Recursion.Basic

/-!
# Forcing and initial data for the transverse provider

An admissible forcing is a raw field that agrees with a supported continuous cylinder `L²` path
whose translation orbit is smooth. Initial data are supported fields of reference-plane
coordinates with the same orbit regularity. Nothing is assumed about the output fields.

## Main definitions

* `Forcing`: admissible forcing for the transverse inverse.
* `InitialData`: admissible initial data for the forward equation (3.30).
* `Forcing.coordinatePath`, `Forcing.velocityPath`, `Forcing.derivativePath`,
  `Forcing.pressurePath`: the forward solution `a`, the velocity `A = FR⊥ a`, its time
  derivative and the pressure `π` of (3.29).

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

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.CylinderSmoothOrbit Euler.CylinderAngleAverage
  Euler.PacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Admissible forcing: a supported continuous `L²` path with smooth translation orbit, zero
angle mean, and pointwise agreement with the raw field. -/
structure Forcing (D : Data U) (raw : VectorField) where
  /-- The forcing as a continuous path of `L²` fields supported in `D.support`. -/
  path : C(Icc (0 : ℝ) D.T,Supported P ℝ^3 D.support D.support_measurable)
  /-- The supported L² forcing path has a smooth joint spatial/angular translation orbit. -/
  path_orbit : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a
    (includePath P D.support D.support_measurable path))
  /-- On [0,T], the raw forcing equals the smooth point representative of the stored supported
  cylinder path. -/
  raw_eq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) =
    pointField P (includePath P D.support D.support_measurable path) path_orbit t
        (x, (θ : AddCircle P))
  /-- Every time slice of the cylinder forcing has zero angular average. -/
  mean_zero : ∀ t, average P (path t : CylinderL2 P ℝ^3) = 0

/-- Admissible initial data: a supported `L²` field of reference-plane coordinates with smooth
translation orbit and zero angle mean. -/
structure InitialData (D : Data U) where
  /-- The initial coordinates as an `L²` field supported in `D.support`. -/
  value : Supported P U D.support D.support_measurable
  /-- The supported initial L² field has a smooth spatial/angular translation orbit. -/
  orbit : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (value : CylinderL2 P U))
  /-- The initial cylinder field has zero angular average. -/
  mean_zero : average P (value : CylinderL2 P U) = 0

/-- The zero initial datum. -/
@[expose] def InitialData.zero (D : Data U) : InitialData P D where
  value := 0
  orbit := by
    simpa only [Submodule.coe_zero, map_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : LiftTangent ↦ (0 : CylinderL2 P U)))
  mean_zero := map_zero _

namespace Data

/-- Clamp a real time into the interval `[0, T]`. -/
@[expose] def clamp (D : Data U) (t : ℝ) : Icc (0 : ℝ) D.T := projIcc 0 D.T D.T_pos.le t

omit [CompleteSpace U] in
/-- Clamping a time already in the interval leaves it unchanged. -/
@[simp] theorem clamp_coe (D : Data U) (t : Icc (0 : ℝ) D.T) : D.clamp t = t :=
  projIcc_of_mem D.T_pos.le t.property

/-- The strain `M` at a space-time point, with time clamped into the interval. -/
@[expose] def strain (D : Data U) (z : Euler.PacketPointJets.Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.M.field (D.clamp z.1) z.2.1

/-- The normal `m` at a space-time point, with time clamped into the interval. -/
@[expose] def normalField (D : Data U) (z : Euler.PacketPointJets.Domain) : ℝ^3 :=
  D.normal.field (D.clamp z.1) z.2.1

end Data

namespace Forcing

variable {P} {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The reference-plane coordinates `a` solving the forward equation (3.30). -/
abbrev coordinatePath := Euler.SourceCylinderEquation.coordinates P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value

/-- The velocity path `A = FR⊥ a`. -/
abbrev velocityPath := Euler.SourceCylinderEquation.velocity P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value

/-- The time derivative `A_t` of the velocity path. -/
abbrev derivativePath :=
    Euler.SourceCylinderEquation.velocityDerivative P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value

/-- The pressure path `π` of (3.29). -/
abbrev pressurePath := Euler.SourceCylinderEquation.pressurePath P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value
  D.M D.normal D.normalLower D.normalLower_pos D.normal_lower

/-- The spatial translation orbit of the velocity path is smooth. -/
theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a
      (includePath P D.support D.support_measurable (G.velocityPath I))) :=
  Euler.SourceCylinderEquation.velocity_contDiff P D.support D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit

/-- The spatial translation orbit of the time-derivative path is smooth. -/
theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a
      (includePath P D.support D.support_measurable (G.derivativePath I))) :=
  Euler.SourceCylinderEquation.velocityDerivative_contDiff P D.support
      D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit

/-- The spatial translation orbit of the pressure path is smooth. -/
theorem pressurePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (G.pressurePath I)) :=
  Euler.SourceCylinderEquation.pressurePath_contDiff P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    D.support_compact G.path_orbit I.orbit

/-- The velocity path is differentiable in time on the closed interval, with the matching
derivative path. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (Euler.VolterraConvolution.extendPath D.T D.T_pos.le (G.velocityPath I))
      (G.derivativePath I t) (Icc (0 : ℝ) D.T) t :=
  Euler.SourceCylinderEquation.velocity_hasDerivWithinAt P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value D.frame_derivative t

end Forcing

end Euler.TransversePacketProvider
