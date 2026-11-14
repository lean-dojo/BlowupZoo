/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Data.CylinderFields

/-!
# The raw corrector operator

The recursion of §3.5 applies the curl correction to raw vector fields. `Data.rawPotential` is
the mean-zero angular primitive of `m × A / D_m` that defines `Q_A` in Lemma 3.2(b), and
`Data.curlCorrector` is its slow curl `C_A = d × Q_A` in deformation coordinates. On the
transverse solution they agree with `Forcing.potentialPath` and `Forcing.corrector`.

## Main definitions

* `Data.rawPotential`: the angular vector potential of a raw field.
* `Data.curlCorrector`: the slow curl of the raw potential.
* `Forcing.curlCorrectorField`: the raw curl correction of the solution as a cylinder field.

## Main results

* `Forcing.rawPotential_eq`, `Forcing.curlCorrector_eq`: the raw operators applied to the
  solution give its potential and corrector.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 7.4, 8.3, 8.4 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.PacketProfileRecursion
  Euler.PacketCylinderField Euler.CylinderSmoothOrbit Euler.SourcePotentialCoefficient

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- The angular vector potential of a raw field `A`: the mean-zero angle primitive of the
potential multiplier of the moving normal applied to `A`. -/
@[expose] def rawPotential (P : ℝ) (A : VectorField) : VectorField := fun z ↦
  Euler.PacketAngularPotential.potential P (D.normal.field (D.clamp z.1) z.2.1)
    (fun θ ↦ A (z.1,(z.2.1,θ))) z.2.2

/-- The slow curl of `rawPotential` in deformation coordinates, defined for every raw field. -/
@[expose] def curlCorrector (P : ℝ) (A : VectorField) : VectorField := fun z ↦
  Core.SpatialCurl.curlLinear
    ((fderiv ℝ (fun y : LiftTangent ↦ D.rawPotential P A (z.1,y)) z.2).comp
      ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field (D.clamp z.1) z.2.1)))

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The raw potential at a point is the pointwise field of the potential path. -/
theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.rawPotential P (G.vector I) (t,(x,θ)) =
      pointField P (G.potentialPath I) (G.potentialPath_orbit I) t (x,(θ : AddCircle P)) := by
  have he : (fun s : ℝ ↦ G.vector I (t,(x,s))) = fun s : ℝ ↦
      pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t (x,(s : AddCircle P)) :=
    funext (fun s ↦ (G.vectorField I).raw_eq t x s)
  rw [Data.rawPotential, Data.clamp_coe, he]
  exact (Euler.CylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (G.fullVelocityPath I) (G.velocityPath_orbit I)
    (G.fullVelocityPath_mean_zero I) (fun t x ↦ D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

/-- The raw curl corrector is the corrector field of the solution. -/
theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P (G.vector I) (t,(x,θ)) = G.corrector I (t,(x,θ)) := by
  have he : (fun y : LiftTangent ↦ D.rawPotential P (G.vector I) (t,y)) =
      fun y : LiftTangent ↦ pointField P (G.potentialPath I) (G.potentialPath_orbit I)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y ↦ G.rawPotential_eq I t y.1 y.2)
  rw [Data.curlCorrector, Data.clamp_coe, he, coverField_fderiv, G.corrector_formula I t x θ]

/-- The raw curl correction of the solution, with the corrector path as its `L²` witness. -/
@[expose] def curlCorrectorField : Field P D.T (D.curlCorrector P (G.vector I)) where
  path := G.correctorPath I
  orbit := G.correctorPath_orbit I
  raw_eq t x θ := (G.curlCorrector_eq I t x θ).trans ((G.correctorField I).raw_eq t x θ)

/-- The curl corrector as a cylinder field is differentiable in time on the closed interval,
with the matching derivative path. -/
theorem curlCorrectorField_time :
    TimeDerivative D.T_pos.le (G.curlCorrectorField I) (G.correctorDerivativeField I) :=
  G.correctorPath_time I

end Forcing
end Euler.TransversePacketProvider
