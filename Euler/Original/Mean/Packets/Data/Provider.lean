/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Forcing.Basic
import Euler.Mean.Reconstruction.Path.TimeDerivative
public import Euler.Original.Mean.Pressure.Representative

/-!
# The raw-field provider for the mean packet equation

The provider takes a raw forcing on the cylinder, given through its smooth L² spatial slices,
and returns the velocity `B` and the normalized scalar pressure `q̄` built from the variational
solve and its classical representatives. It is a total function on raw fields; its equation
(3.19) is proved on the admissible domain, with no smooth time extension across the endpoints.

## Main definitions

* `vector`: the velocity `B` returned by the mean inverse.
* `scalar`: the normalized pressure `q̄`.
* `meanSolve`: the total raw-field mean solver.

## Main results

* `equation`: the raw mean equation (3.19) with the normalized pressure.
* `meanSolve_of_admissible`: on admissible forcing the solver returns the provider fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory ContinuousLinearMap Euler.MeanScalarPressure Euler.MeanSmoothRepresentative
  Euler.MeanTimeContinuousTranslation Euler.MeanPathTimeDerivative Euler.VolterraConvolution
  Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped ContDiff Gradient

namespace Data

/-- The retraction of `ℝ` onto `[0, T]`, used only to define the raw field outside its domain. -/
@[expose] def clamp (D : Data) (t : ℝ) : Icc (0 : ℝ) D.T := projIcc 0 D.T D.T_pos.le t

/-- Clamping a time already in `[0, T]` does nothing. -/
@[simp] theorem clamp_coe (D : Data) (t : Icc (0 : ℝ) D.T) : D.clamp t = t :=
  projIcc_of_mem D.T_pos.le t.property

/-- The inverse frame at a point of the cylinder domain, with time clamped to `[0, T]`. -/
@[expose] def inverseFrame (D : Data) (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.FInv (D.clamp z.1) z.2.1

/-- The velocity gradient `M` at a point of the cylinder domain, with time clamped to `[0, T]`. -/
@[expose] def strain (D : Data) (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.M.field (D.clamp z.1) z.2.1

end Data

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- Velocity returned by the mean inverse. -/
@[expose] def vector : VectorField := fun z ↦
  pathRepresentative D.T G.velocityPath G.velocityPath_orbit (D.clamp z.1) z.2.1

/-- The time derivative `B_t` of the velocity, continuous on `[0, T]`. -/
@[expose] def vectorDerivative : VectorField := fun z ↦
  pathRepresentative D.T G.derivativePath G.derivativePath_orbit (D.clamp z.1) z.2.1

/-- The normalized scalar pressure returned by the radial construction. -/
@[expose] def scalar : ScalarField := fun z ↦
  pressureScalar D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit
    (D.clamp z.1) z.2.1

/-- The representative of the prescribed forcing is the original raw field, pointwise. -/
theorem forcingRepresentative_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    pathRepresentative D.T G.path G.path_orbit t x = raw (t,(x,θ)) := by
  have hrep : (G.path t : ℝ^3 → ℝ^3) =ᵐ[volume] (G.slices t).field := by
    rw [G.path_eq]
    exact (G.slices t).toLp_ae
  have he := representative_unique (G.path t)
    (pathTranslation_evaluation_contDiff D.T G.path G.path_orbit t) (G.slices t).field
    (G.slices t).smooth.continuous hrep
  exact (congrFun he x).trans (G.raw_eq t x θ).symm

/-- The provider velocity does not depend on the angle. -/
theorem vector_angle_independent (t : ℝ) (x : ℝ^3) (θ η : ℝ) :
    G.vector (t,(x,θ)) = G.vector (t,(x,η)) := by rfl

/-- The provider pressure does not depend on the angle. -/
theorem scalar_angle_independent (t : ℝ) (x : ℝ^3) (θ η : ℝ) :
    G.scalar (t,(x,θ)) = G.scalar (t,(x,η)) := by rfl

/-- The provider velocity is smooth in space and angle at every time. -/
theorem vector_spatial_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ G.vector (t,y)) :=
  (pathRepresentative_smooth D.T G.velocityPath G.velocityPath_orbit (D.clamp t)).comp contDiff_fst

/-- The provider pressure is smooth in space at every time. -/
theorem scalar_spatial_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ G.scalar (t,y)) :=
  (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).1.comp
        contDiff_fst

/-- `vectorDerivative` is the time derivative of `vector` within `[0, T]`, endpoints included. -/
theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivWithinAt (fun r ↦ G.vector (r,(x,θ))) (G.vectorDerivative (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t := by
  have ht := representative_hasDerivWithinAt D.T D.T_pos.le G.velocityPath G.derivativePath
    G.velocityPath_time G.velocityPath_orbit G.derivativePath_orbit t x
  simpa only [vector, vectorDerivative, pathRepresentative, Data.clamp, extendPath,
    projIcc_of_mem D.T_pos.le t.property] using ht

/-- The raw mean equation, with the normalized scalar pressure. -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.vectorDerivative (t,(x,θ))+D.strain (t,(x,θ)) (G.vector (t,(x,θ)))+
      (D.inverseFrame (t,(x,θ))).adjoint (∇ (fun y ↦ G.scalar (t,(y,θ))) x) =
        raw (t,(x,θ)) := by
  have hp := pressureScalar_equation D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit
    D.T_pos D.opF_time D.M D.strain_equation D.FInv D.inverse_right
    G.velocityPath_orbit G.derivativePath_orbit G.path_orbit t x
  have hp := hp.trans (G.forcingRepresentative_eq t x θ)
  simpa only [vector, vectorDerivative, scalar, Data.strain, Data.inverseFrame, Data.clamp_coe]
      using hp

end Forcing

/-- The mean solver on raw forcing: the provider velocity and pressure when the forcing is
admissible, and zero otherwise. -/
@[expose] def meanSolve (D : Data) (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty (Forcing D raw) then
    let G := Classical.choice h
    (G.vector,G.scalar)
  else (0,0)

/-- On an admissible forcing the mean solver returns the chosen provider fields. -/
theorem meanSolve_of_admissible (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    meanSolve D raw = ((Classical.choice h).vector,(Classical.choice h).scalar) := by
  simp only [meanSolve, dite_eq_left h]

end Euler.MeanPacketProvider
