/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Parity

public import Euler.Transverse.Packets.Primary.Fields.Field
import Euler.Analysis.Cylinder.Support.Local
public import Euler.Transverse.Packets.Corrector.Operator
import Euler.Transverse.Packets.Corrector.Parity

/-!
# The corrector of the primary solution

The primary velocity and its time derivative give `Q_A`, `Q_{A,t}`, `C_A` and `C_{A,t}` of Lemma
3.2(b). The resulting field is the raw `curlCorrector` used by the recursion, including at the
junction. The corrector vanishes outside the support and is odd.

## Main definitions

* `Euler.TransversePacketPrimary.potentialPath`, `Euler.TransversePacketPrimary.correctorPath`:
  the paths of `Q_A` and `C_A`, with their time derivatives.
* `Euler.TransversePacketPrimary.corrector`, `Euler.TransversePacketPrimary.correctorDerivative`:
  the pointwise corrector and its time derivative.
* `Euler.TransversePacketPrimary.correctorField`: the corrector as a cylinder field.

## Main results

* `Euler.TransversePacketPrimary.curlCorrector_eq`: the raw curl corrector is the primary
  corrector.
* `Euler.TransversePacketPrimary.corrector_zero_outside`: the corrector vanishes outside the
  support.
* `Euler.TransversePacketPrimary.curlCorrector_odd`: the curl corrector is odd.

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

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.CylinderSmoothOrbit Euler.SourcePotentialCoefficient
  Euler.PacketProfileRecursion Euler.VolterraConvolution Euler.TransversePacketProvider
  Euler.PacketCylinderField
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The vector-potential path `Q_A`. -/
@[expose] def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialPath P D.potentialCoefficientPath (velocityPath τ hτ hτT B Y)

/-- The time derivative of the vector potential. -/
@[expose] def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)

/-- The spatial translation orbit of the vector-potential path `Q_A` is smooth. -/
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (potentialPath τ hτ hτT B Y)) :=
  Euler.CylinderPotential.potentialPath_orbit P D.potentialCoefficientPath
      D.potentialCoefficientPath_orbit
    (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)

/-- The spatial translation orbit of the time derivative of the vector potential is smooth. -/
private theorem potentialTimePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (potentialTimePath τ hτ hτT B Y)) :=
  Euler.CylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath
      D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)

/-- The vector-potential path `Q_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
private theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (potentialPath τ hτ hτT B Y))
      (potentialTimePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (velocityPath τ hτ hτT B Y)
        (derivativePath τ hτ hτT B Y)
    D.potentialCoefficientPath_time (velocityPath_time τ hτ hτT B Y) t

/-- The curl-corrector path `C_A`. -/
@[expose] def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.path P D.FInv.field (potentialPath τ hτ hτT B Y)

/-- The time derivative of the curl corrector. -/
@[expose] def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  Euler.CylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)

/-- The spatial translation orbit of the curl-corrector path `C_A` is smooth. -/
theorem correctorPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (correctorPath τ hτ hτT B Y)) :=
  Euler.CylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)

/-- The spatial translation orbit of the time derivative of the curl corrector is smooth. -/
theorem correctorTimePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (correctorTimePath τ hτ hτT B Y)) :=
  Euler.CylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y)

/-- The curl-corrector path `C_A` is differentiable in time on the closed interval, with the
matching derivative path. -/
private theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (correctorPath τ hτ hτT B Y))
      (correctorTimePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  Euler.CylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y)
    D.inverse_hasDerivWithinAt (potentialPath_time τ hτ hτT B Y) t

/-- The primary corrector `C_A`, as the pointwise field of the corrector path. -/
def corrector : VectorField := fun z ↦
  pointField P (correctorPath τ hτ hτT B Y) (correctorPath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The time derivative of the primary corrector, as a pointwise field. -/
@[expose] def correctorDerivative : VectorField := fun z ↦
  pointField P (correctorTimePath τ hτ hτT B Y) (correctorTimePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

/-- The pointwise field of the velocity path has zero angle mean. -/
private theorem velocityPath_raw_mean_zero (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, pointField P (velocityPath τ hτ hτT B Y)
      (velocityPath_orbit τ hτ hτT B Y) t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector,Data.clamp_coe] using vector_mean_zero τ hτ hτT B Y t x

/-- The raw potential at a point is the pointwise field of the primary potential path. -/
private theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.rawPotential P (vector τ hτ hτT B Y) (t,(x,θ)) =
      pointField P (potentialPath τ hτ hτT B Y)
        (potentialPath_orbit τ hτ hτT B Y) t (x, (θ : AddCircle P)) := by
  have he : (fun s : ℝ ↦ vector τ hτ hτT B Y (t,(x,s))) = fun s : ℝ ↦
      pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t
          (x, (s : AddCircle P)) :=
    funext (fun s ↦ (vectorField τ hτ hτT B Y).raw_eq t x s)
  rw [Data.rawPotential,Data.clamp_coe,he]
  exact (Euler.CylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (velocityPath_raw_mean_zero τ hτ hτT B Y) (fun t x ↦ D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

/-- The primary corrector is the curl matrix applied to the potential. -/
private theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    corrector τ hτ hτT B Y (t,(x,θ)) =
      Core.SpatialCurl.curlLinear
        ((Euler.LiftedWeakDerivative.fieldFDeriv P
          (pointField P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) t)
            (x, (θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field t x))) := by
  change Euler.CylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) (D.clamp t)
        (x, (θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact Euler.CylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) t (x,(θ : AddCircle P))

/-- The raw curl corrector is the primary corrector. -/
theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ)) = corrector τ hτ hτT B Y (t,(x,θ)) := by
  have he : (fun y : LiftTangent ↦ D.rawPotential P (vector τ hτ hτT B Y) (t,y)) =
      fun y : LiftTangent ↦
          pointField P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y ↦ rawPotential_eq τ hτ hτT B Y t y.1 y.2)
  rw [Data.curlCorrector,Data.clamp_coe,he,coverField_fderiv,corrector_formula τ hτ hτT B Y t x θ]

/-- The corrector as a cylinder field. -/
@[expose] def correctorField : Field P D.T (D.curlCorrector P (vector τ hτ hτT B Y)) where
  path := correctorPath τ hτ hτT B Y
  orbit := correctorPath_orbit τ hτ hτT B Y
  raw_eq t x θ :=
      (curlCorrector_eq τ hτ hτT B Y t x θ).trans (by simp only [corrector, Data.clamp_coe])

/-- The corrector derivative as a cylinder field. -/
@[expose] def correctorDerivativeField : Field P D.T (correctorDerivative τ hτ hτT B Y) where
  path := correctorTimePath τ hτ hτT B Y
  orbit := correctorTimePath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [correctorDerivative,Data.clamp_coe]

/-- The corrector as a cylinder field is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem correctorField_time : TimeDerivative D.T_pos.le
    (correctorField τ hτ hτT B Y) (correctorDerivativeField τ hτ hτT B Y) :=
  correctorPath_time τ hτ hτT B Y

end Euler.TransversePacketPrimary

namespace Euler.TransversePacketPrimary

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.CylinderSmoothOrbit Euler.CylinderLocalSupport
  Euler.PacketProfileRecursion Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- At each time, the vector-potential path `Q_A` is supported in the spatial support of the
data. -/
private theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    potentialPath τ hτ hτT B Y t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  Euler.CylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (velocityPath τ hτ hτT B Y) D.potentialCoefficientPath (velocityPath_supported τ hτ hτT B Y) t

/-- At each time, the curl-corrector path `C_A` is supported in the spatial support of the data. -/
private theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    correctorPath τ hτ hτT B Y t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) D.FInv.field D.support_compact.isClosed
    (potentialPath_supported τ hτ hτT B Y) t

/-- The corrector field vanishes outside the spatial support of the data. -/
theorem corrector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    corrector τ hτ hτT B Y (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorPath τ hτ hτT B Y)
    (correctorPath_orbit τ hτ hτT B Y) D.support_compact.isClosed
    (correctorPath_supported τ hτ hτT B Y) (D.clamp t) (x,(θ : AddCircle P)) hx

end Euler.TransversePacketPrimary


namespace Euler.TransversePacketPrimary

open Set Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.CylinderFieldReflection

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hSym hF hM hH hY

/-- The curl corrector `C_A` is odd under the joint spatial and angular reflection. -/
theorem curlCorrector_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B Y) (t,(-x,-θ)) =
      -D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ)) := by
  apply D.curlCorrector_odd P (vector τ hτ hτT B Y) t
  · simpa only [Data.clamp_coe] using D.inverse_even hF t
  · exact (vectorField τ hτ hτT B Y).raw_smooth t
  · exact vector_periodic τ hτ hτT B Y t
  · exact vector_mean_zero τ hτ hτT B Y t
  · exact vector_odd τ hτ hτT B Y hSym hF hM hH hY t

end Euler.TransversePacketPrimary
