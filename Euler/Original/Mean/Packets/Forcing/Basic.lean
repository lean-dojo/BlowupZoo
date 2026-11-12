/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.Forcing.TimeLp
import Euler.Analysis.Continuous.Forcing.Translation

public import Euler.Original.Mean.Packets.Data.Basic
public import Euler.Packets.Profile.Recursion.Basic
import Euler.Original.Mean.Classical.SpatialTime
public import Euler.Analysis.Lp.Smooth.Field.Basic
public import Euler.Original.Mean.Continuous.Pressure

/-!
# Admissible mean forcing and its solution paths

A raw mean forcing is admissible when its spatial slices are smooth and in L², with spatial L²
jets continuous in time. All translation regularity is then derived. The solution paths, the
velocity, acceleration, time derivative and pressure force, are produced by the source inverse
and inherit smooth translation orbits.

## Main definitions

* `Forcing`: admissible raw mean forcing.
* `Forcing.solution`: the strong mean evolution with this forcing.

## Main results

* `Forcing.velocityPath_orbit`: the velocity path has a smooth translation orbit.
* `Forcing.pressureForcePath_orbit`: the pressure force path has a smooth translation orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 8 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanCoefficients
  Euler.MeanVariationalInverse Euler.MeanTimeTranslation Euler.MeanOperatorTranslation
  Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath Euler.TimeLp
  Euler.VolterraConvolution Euler.PacketProfileRecursion
open scoped ContDiff

/-- Admissible mean forcing: on `[0, T]` the raw field is angle independent and given by smooth
spatial slices whose L² jets are continuous in time. -/
structure Forcing (D : Data) (raw : VectorField) where
  /-- The spatial slice of the forcing at each time, a smooth field with all derivatives in L². -/
  slices : ℝ → EulerLpTranslation.SmoothL2Field ℝ^3
  /-- Every L² jet of the slices is continuous in time on `[0, T]`. -/
  jets_continuous : ∀ n, Continuous (fun t : Icc (0 : ℝ) D.T ↦ (slices t).jetLp n)
  /-- The forcing as a continuous path in L². -/
  path : C(Icc (0 : ℝ) D.T,L2)
  /-- The path is the L² class of the slices. -/
  path_eq : ∀ t, path t = (slices t).toLp
  /-- On `[0, T]` the raw cylinder field is the slice, independent of the angle. -/
  raw_eq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (slices t).field x

namespace Data

variable (D : Data)

/-- The frame multiplier path has a smooth translation orbit. -/
private theorem opF_orbit : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath D.T a D.opF) := by
  simpa only [opF, translatePath_operatorPath] using operatorPathTranslation_contDiff D.T D.F

/-- The multiplier path of `F_t` has a smooth translation orbit. -/
private theorem opF₁_orbit : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath D.T a D.opF₁) := by
  simpa only [opF₁, translatePath_operatorPath] using operatorPathTranslation_contDiff D.T D.F₁

/-- The frame is the identity at time zero. -/
theorem opF_initial : D.opF ⟨0, le_rfl, D.T_pos.le⟩ = ContinuousLinearMap.id ℝ L2 := by
  apply ContinuousLinearMap.ext
  intro v
  have hi := D.opInv_left ⟨0, le_rfl, D.T_pos.le⟩ v
  rw [D.opInv_initial] at hi
  exact hi

end Data

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The Bochner L² class of the prescribed forcing. -/
@[expose] def lp : TimeLp D.T L2 := pathLp D.T D.T_pos.le G.path

/-- The L² time class of the forcing is represented by its continuous path. -/
theorem lp_rep : (G.lp : ℝ → L2) =ᵐ[timeMeasure D.T] extendPath D.T D.T_pos.le G.path :=
  pathLp_ae D.T D.T_pos.le G.path

/-- The forcing class has a smooth translation orbit. -/
theorem lp_orbit : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation D.T a G.lp) :=
  Euler.MeanForcing.forcing_translation_contDiff D.T G.slices
    (Euler.ContinuousForcing.spatialJets_memLp D.T D.T_pos.le G.slices G.jets_continuous) G.lp
    (Euler.ContinuousForcing.forcing_representation D.T D.T_pos.le G.slices G.path G.path_eq G.lp
        G.lp_rep)

/-- The forcing path has a smooth translation orbit. -/
theorem path_orbit : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a G.path) :=
  Euler.ContinuousForcing.forcing_translation_contDiff
    (fun t : Icc (0 : ℝ) D.T ↦ G.slices t) G.jets_continuous G.path G.path_eq

/-- The strong mean evolution with this forcing. -/
abbrev solution := D.evolution G.lp

/-- The L² coordinate velocity has a smooth translation orbit. -/
private theorem coordinate_orbit : ContDiff ℝ ∞
    (fun a : ℝ^3 ↦ timeSolenoidalTranslation D.T a G.solution.velocityLp) :=
  Euler.MeanSourceSpatialRegularity.velocity_translation_contDiff
    D.T D.T_pos.le D.ℓ D.ℓ_pos D.F D.F₁ D.H D.M0 D.opInv D.Be D.Bc D.L D.r
    D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter D.exterior_lower D.core_lower
    D.opInv_left D.opF_time D.opInv_right D.K D.K_nonneg D.opInv_initial D.curvature_upper D.small
    G.lp G.solution G.lp_orbit

/-- The coordinate acceleration has a smooth translation orbit. -/
private theorem acceleration_orbit : ContDiff ℝ ∞
    (fun a : ℝ^3 ↦ timeSolenoidalTranslation D.T a G.solution.acceleration) :=
  G.solution.acceleration_orbit_contDiff D.frameLower D.frameLower_pos D.frame_lower
    D.opF_orbit D.opF₁_orbit G.coordinate_orbit G.lp_orbit

/-- The coordinate velocity path has a smooth translation orbit. -/
theorem coordinatePath_orbit : ContDiff ℝ ∞
    (fun a : ℝ^3 ↦ coordinatePathTranslation D.T a G.solution.coordinateVelocityPath) :=
  G.solution.coordinateVelocityPath_translation_contDiff D.T_pos G.coordinate_orbit
      G.acceleration_orbit

/-- The continuous mean velocity path `B`. -/
abbrev velocityPath := G.solution.continuousVelocity
/-- The continuous coordinate acceleration path `z_tt`. -/
abbrev accelerationPath :=
  G.solution.classicalAcceleration D.frameLower D.frameLower_pos D.frame_lower G.path
/-- The continuous physical derivative path `B_t`. -/
abbrev derivativePath :=
  G.solution.classicalPhysicalDerivative D.frameLower D.frameLower_pos D.frame_lower G.path
/-- The continuous pressure force path `dq̄`. -/
abbrev pressureForcePath :=
  G.solution.pressurePath D.frameLower D.frameLower_pos D.frame_lower G.path

/-- The velocity path has a smooth translation orbit. -/
theorem velocityPath_orbit : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a G.velocityPath) :=
  G.solution.continuousVelocity_translation_contDiff
    (G.solution.velocityField_translation_contDiff D.opF_orbit G.coordinate_orbit)
    (G.solution.velocityDerivative_translation_contDiff D.opF_orbit D.opF₁_orbit
      G.coordinate_orbit G.acceleration_orbit)

/-- The acceleration path has a smooth translation orbit. -/
private theorem accelerationPath_orbit :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation D.T a G.accelerationPath) :=
  G.solution.classicalAcceleration_translation_contDiff D.frameLower D.frameLower_pos D.frame_lower
    G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.path_orbit

/-- The time-derivative path has a smooth translation orbit. -/
theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a G.derivativePath) :=
  G.solution.classicalPhysicalDerivative_translation_contDiff D.frameLower D.frameLower_pos
    D.frame_lower G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.path_orbit

/-- The pressure force path has a smooth translation orbit. -/
theorem pressureForcePath_orbit :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a G.pressureForcePath) :=
  G.solution.pressurePath_translation_contDiff D.frameLower D.frameLower_pos D.frame_lower G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.accelerationPath_orbit G.path_orbit

/-- The velocity path has derivative `B_t` within `[0, T]`. -/
theorem velocityPath_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le G.velocityPath) (G.derivativePath t)
    (Icc (0 : ℝ) D.T) t :=
  G.solution.continuousVelocity_hasDerivWithinAt D.frameLower D.frameLower_pos D.frame_lower G.path
    D.T_pos G.lp_rep D.opF_time

end Forcing

end Euler.MeanPacketProvider
