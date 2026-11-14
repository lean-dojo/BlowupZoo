/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Data.Time
public import Euler.Transverse.Packets.Provider
public import Euler.Analysis.Cylinder.SlowCurl.Time
public import Euler.Analysis.Cylinder.Potential.Time

/-!
# Potential and slow curl of the transverse solution

For the velocity `A` of (3.29), Lemma 3.2(b) defines `Q_A = −∂θ⁻¹(m × A / Dm)` and `C_A = d × Q_A`.
These fields and their time derivatives are built from the constructed transverse solution.

## Main definitions

* `Forcing.potentialPath`, `Forcing.potentialTimePath`: the vector potential `Q_A` and its time
  derivative.
* `Forcing.correctorPath`, `Forcing.correctorTimePath`: the curl correction `C_A` and its time
  derivative.
* `Forcing.corrector`, `Forcing.correctorDerivative`: their pointwise representatives.

## Main results

* `Forcing.potentialPath_time`, `Forcing.correctorPath_time`: the time derivatives of `Q_A` and
  `C_A`.
* `Forcing.corrector_formula`: `C_A` is the slow curl of `Q_A` with the inverse deformation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.MeanCoefficients
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.CylinderSmoothOrbit
  Euler.SourcePotentialCoefficient Euler.PacketProfileRecursion Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance

/-- The vector-potential multiplier path built from the moving normal `m`. -/
abbrev potentialCoefficientPath :=
  potentialCoefficient D.normal D.normalLower D.normalLower_pos D.normal_lower

/-- The spatial translation orbit of the potential coefficient path is smooth. -/
theorem potentialCoefficientPath_orbit :
    ContDiff ℝ ∞ (translateCoefficientPath D.potentialCoefficientPath) :=
  potentialCoefficient_translation_contDiff D.normal D.normalLower D.normalLower_pos D.normal_lower

/-- The potential coefficient path is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem potentialCoefficientPath_time (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt
      (fun r ↦
        extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) D.T D.T_pos.le D.potentialCoefficientPath r x)
      (extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) D.T D.T_pos.le D.potentialDerivative t x)
      (Icc (0 : ℝ) D.T) t := by
  exact (D.potential_hasDerivWithinAt ⟨t, ht⟩ x).congr_deriv
    (congrArg (fun s : Icc (0 : ℝ) D.T ↦ D.potentialDerivative s x)
      (projIcc_of_mem D.T_pos.le ht).symm)

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup (Supported P ℝ^3 D.support D.support_measurable) :=
    inferInstance
private local instance : NormedSpace ℝ (Supported P ℝ^3 D.support D.support_measurable) :=
    inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,LiftL2 P) := inferInstance

/-- The velocity path as a path in the full cylinder `L²` space. -/
abbrev fullVelocityPath := includePath P D.support D.support_measurable (G.velocityPath I)
/-- The time-derivative path as a path in the full cylinder `L²` space. -/
abbrev fullDerivativePath := includePath P D.support D.support_measurable (G.derivativePath I)

/-- The full velocity path is differentiable in time on the closed interval, with the matching
derivative path. -/
theorem fullVelocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.fullVelocityPath I))
      (G.fullDerivativePath I t) (Icc (0 : ℝ) D.T) t :=
  (Supported P ℝ^3 D.support D.support_measurable).subtypeL.hasFDerivAt.comp_hasDerivWithinAt
    (t : ℝ) (G.velocityPath_time I t)

/-- The vector-potential path `Q_A`. -/
@[expose] def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialPath P D.potentialCoefficientPath (G.fullVelocityPath I)

/-- The time derivative of the vector potential `Q_A`. -/
@[expose] def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (G.fullVelocityPath I) (G.fullDerivativePath I)

/-- The spatial translation orbit of the vector-potential path `Q_A` is smooth. -/
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (G.potentialPath I)) :=
  Euler.CylinderPotential.potentialPath_orbit P D.potentialCoefficientPath
      D.potentialCoefficientPath_orbit
    (G.fullVelocityPath I) (G.velocityPath_orbit I)

/-- The spatial translation orbit of the time derivative of the vector potential is smooth. -/
theorem potentialTimePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (G.potentialTimePath I)) :=
  Euler.CylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath
      D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (G.fullVelocityPath I) (G.fullDerivativePath I) (G.velocityPath_orbit I)
        (G.derivativePath_orbit I)

/-- The vector-potential path `Q_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.potentialPath I))
      (G.potentialTimePath I t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (G.fullVelocityPath I) (G.fullDerivativePath I)
    D.potentialCoefficientPath_time (G.fullVelocityPath_time I) t

/-- The curl-corrector path `C_A`. -/
@[expose] def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.path P D.FInv.field (G.potentialPath I)

/-- The time derivative of the curl correction `C_A`. -/
@[expose] def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (G.potentialPath I) (G.potentialTimePath I)

/-- The spatial translation orbit of the curl-corrector path `C_A` is smooth. -/
theorem correctorPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (G.correctorPath I)) :=
  Euler.CylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I)

/-- The spatial translation orbit of the time derivative of the curl corrector is smooth. -/
theorem correctorTimePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (G.correctorTimePath I)) :=
  Euler.CylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit (G.potentialPath I)
        (G.potentialTimePath I)
    (G.potentialPath_orbit I) (G.potentialTimePath_orbit I)

/-- The curl-corrector path `C_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.correctorPath I))
      (G.correctorTimePath I t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (G.potentialPath I) (G.potentialTimePath I) (G.potentialPath_orbit I)
        (G.potentialTimePath_orbit I)
    D.inverse_hasDerivWithinAt (G.potentialPath_time I) t

/-- The curl correction `C_A` as a pointwise field. -/
@[expose] def corrector : VectorField := fun z ↦
  pointField P (G.correctorPath I) (G.correctorPath_orbit I)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative of `C_A` as a pointwise field. -/
@[expose] def correctorDerivative : VectorField := fun z ↦
  pointField P (G.correctorTimePath I) (G.correctorTimePath_orbit I)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The full velocity path has zero angle mean. -/
theorem fullVelocityPath_mean_zero (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I)
      t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector, Euler.SourceCylinderClassical.field, Data.clamp_coe] using
      G.vector_mean_zero I
      t x

/-- The corrector is the slow curl of `Q_A` taken with the inverse deformation. -/
theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.corrector I (t,(x,θ)) =
      Core.SpatialCurl.curlLinear
        ((Euler.LiftedWeakDerivative.fieldFDeriv P
          (pointField P (G.potentialPath I) (G.potentialPath_orbit I) t) (x,(θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field t x))) := by
  change Euler.CylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I) (D.clamp t) (x,(θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact Euler.CylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I) t (x,(θ : AddCircle P))

end Forcing
end Euler.TransversePacketProvider
