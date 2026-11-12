/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Joined.Support
public import Euler.Transverse.Packets.Corrector.Operator

/-!
# The corrector of the joined solution

The joined velocity and its time derivative give `Q_A`, `Q_{A,t}`, `C_A` and `C_{A,t}` of Lemma
3.2(b). The resulting field is the raw `curlCorrector` used by the recursion, including at the
junction `t = t0`.

## Main definitions

* `Euler.TransversePacketJoin.potentialPath`, `Euler.TransversePacketJoin.correctorPath`: the
  paths of `Q_A` and `C_A`, with their time derivatives.
* `Euler.TransversePacketJoin.corrector`, `Euler.TransversePacketJoin.correctorDerivative`: the
  pointwise corrector and its time derivative.
* `Euler.TransversePacketJoin.correctorField`: the corrector as a cylinder field.

## Main results

* `Euler.TransversePacketJoin.corrector_formula`: the corrector is the curl of the potential.
* `Euler.TransversePacketJoin.curlCorrector_eq`: the raw curl corrector is the joined corrector.
* `Euler.TransversePacketJoin.correctorField_time`: the corrector is differentiable in time.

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

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderSmoothOrbit Euler.SourcePotentialCoefficient Euler.PacketProfileRecursion
  Euler.VolterraConvolution Euler.TransversePacketProvider Euler.PacketCylinderField
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The vector-potential path `Q_A`. -/
@[expose] def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialPath P D.potentialCoefficientPath (velocityPath τ hτ hτT B G)

/-- The time derivative of the vector potential. -/
@[expose] def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)

/-- The spatial translation orbit of the vector-potential path `Q_A` is smooth. -/
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (potentialPath τ hτ hτT B G)) :=
  Euler.CylinderPotential.potentialPath_orbit P D.potentialCoefficientPath
      D.potentialCoefficientPath_orbit
    (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)

/-- The spatial translation orbit of the time derivative of the vector potential is smooth. -/
private theorem potentialTimePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (potentialTimePath τ hτ hτT B G)) :=
  Euler.CylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath
      D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)

/-- The vector-potential path `Q_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
private theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (potentialPath τ hτ hτT B G))
      (potentialTimePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (velocityPath τ hτ hτT B G)
        (derivativePath τ hτ hτT B G)
    D.potentialCoefficientPath_time (velocityPath_time τ hτ hτT B G) t

/-- The curl-corrector path `C_A`. -/
@[expose] def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.path P D.FInv.field (potentialPath τ hτ hτT B G)

/-- The time derivative of the curl corrector. -/
@[expose] def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)

/-- The spatial translation orbit of the curl-corrector path `C_A` is smooth. -/
theorem correctorPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (correctorPath τ hτ hτT B G)) :=
  Euler.CylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)

/-- The spatial translation orbit of the time derivative of the curl corrector is smooth. -/
theorem correctorTimePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (correctorTimePath τ hτ hτT B G)) :=
  Euler.CylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G)

/-- The curl-corrector path `C_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
private theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (correctorPath τ hτ hτT B G))
      (correctorTimePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G)
    D.inverse_hasDerivWithinAt (potentialPath_time τ hτ hτT B G) t

/-- The joined corrector `C_A`, as the pointwise field of the corrector path. -/
@[expose] def corrector : VectorField := fun z ↦
  pointField P (correctorPath τ hτ hτT B G) (correctorPath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative of the joined corrector, as a pointwise field. -/
@[expose] def correctorDerivative : VectorField := fun z ↦
  pointField P (correctorTimePath τ hτ hτT B G) (correctorTimePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The pointwise field of the velocity path has zero angle mean. -/
private theorem velocityPath_raw_mean_zero (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, pointField P (velocityPath τ hτ hτT B G)
      (velocityPath_orbit τ hτ hτT B G) t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector,Data.clamp_coe] using vector_mean_zero τ hτ hτT B G t x

/-- The raw potential at a point is the pointwise field of the joined potential path. -/
private theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.rawPotential P (vector τ hτ hτT B G) (t,(x,θ)) =
      pointField P (potentialPath τ hτ hτT B G)
        (potentialPath_orbit τ hτ hτT B G) t (x, (θ : AddCircle P)) := by
  have he : (fun s : ℝ ↦ vector τ hτ hτT B G (t,(x,s))) = fun s : ℝ ↦
      pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G) t
          (x, (s : AddCircle P)) :=
    funext (fun s ↦ (vectorField τ hτ hτT B G).raw_eq t x s)
  rw [Data.rawPotential,Data.clamp_coe,he]
  exact (Euler.CylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (velocityPath_raw_mean_zero τ hτ hτT B G) (fun t x ↦ D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

/-- The joined corrector is the curl matrix applied to the potential. -/
private theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    corrector τ hτ hτT B G (t,(x,θ)) =
      Core.SpatialCurl.curlLinear
        ((Euler.LiftedWeakDerivative.fieldFDeriv P
          (pointField P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) t)
            (x, (θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field t x))) := by
  change Euler.CylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) (D.clamp t)
        (x, (θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact Euler.CylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) t (x,(θ : AddCircle P))

/-- The raw curl corrector is the joined corrector. -/
theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ)) = corrector τ hτ hτT B G (t,(x,θ)) := by
  have he : (fun y : LiftTangent ↦ D.rawPotential P (vector τ hτ hτT B G) (t,y)) =
      fun y : LiftTangent ↦
          pointField P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y ↦ rawPotential_eq τ hτ hτT B G t y.1 y.2)
  rw [Data.curlCorrector,Data.clamp_coe,he,coverField_fderiv,corrector_formula τ hτ hτT B G t x θ]

/-- The corrector as a cylinder field. -/
@[expose] def correctorField : Field P D.T (D.curlCorrector P (vector τ hτ hτT B G)) where
  path := correctorPath τ hτ hτT B G
  orbit := correctorPath_orbit τ hτ hτT B G
  raw_eq t x θ :=
      (curlCorrector_eq τ hτ hτT B G t x θ).trans (by simp only [corrector, Data.clamp_coe])

/-- The corrector derivative as a cylinder field. -/
@[expose] def correctorDerivativeField : Field P D.T (correctorDerivative τ hτ hτT B G) where
  path := correctorTimePath τ hτ hτT B G
  orbit := correctorTimePath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [correctorDerivative,Data.clamp_coe]

/-- The corrector as a cylinder field is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem correctorField_time : TimeDerivative D.T_pos.le
    (correctorField τ hτ hτT B G) (correctorDerivativeField τ hτ hτT B G) :=
  correctorPath_time τ hτ hτT B G

end Euler.TransversePacketJoin
