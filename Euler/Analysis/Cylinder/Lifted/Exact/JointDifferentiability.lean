/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lifted.Exact.Pointwise
import Euler.Analysis.Bounded.EvaluationDifferentiation

/-!
# Joint differentiability of exact lifted fields

The pointwise field of a solved Sobolev path, read on the real cover `ℝ × (ℝ³ × ℝ)` with time
clamped to `[0, T]`, is jointly Fréchet differentiable in time and space. Bounded Sobolev point
evaluation gives the time remainder estimate, so joint differentiability is proved and not assumed.
The file ends with the normalized equation written through the full Fréchet derivative of the
covering-space velocity, the form needed for the change to physical coordinates.

## Main definitions

* `rawField`: the pointwise field on the cover, with time clamped to `[0, T]`
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawVelocity`: the covering-space velocity of an
  exact lifted packet
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawPressure`: the covering-space pressure of an
  exact lifted packet

## Main results

* `rawField_hasFDerivAt`: at times where the Sobolev path is differentiable, the covering-space
  field is jointly Fréchet differentiable
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawVelocity_hasFDerivAt`: the covering-space
  velocity is jointly Fréchet differentiable at interior times
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.raw_normalized_equation`: the normalized equation
  written through the full Fréchet derivative of the covering-space velocity, as needed for the
  change to physical coordinates

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.SobolevPointEvaluation Euler.SobolevJointEvaluation Euler.MetricTransport
  Euler.LiftedWeakDerivative Euler.CylinderSmoothOrbit Euler.VolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

/-- The pointwise field on the cover, with time clamped to `[0, T]`. -/
@[expose] def rawField (hT : 0 ≤ T) (q : ℝ × LiftTangent) : ℝ^3 :=
  A.pointField (projIcc 0 T hT q.1) (coveringMap P q.2)

/-- At times where the Sobolev path is differentiable, the covering-space field is jointly Fréchet
differentiable. -/
private theorem rawField_hasFDerivAt (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc 0 T)
    (u' : SobolevSpace P 3)
    (hd : HasDerivAt (extendPath T hT (A.realization 3)) u' t) (z : LiftTangent) :
    HasFDerivAt (A.rawField hT)
      (((toSpanSingleton ℝ (pointEvaluation P (coveringMap P z) u')).comp (fst ℝ ℝ LiftTangent)) +
        (fieldFDeriv P (A.pointField ⟨t,ht⟩) (coveringMap P z)).comp (snd ℝ ℝ LiftTangent))
          (t,z) := by
  let E := fun y : LiftTangent ↦ pointEvaluation P (coveringMap P y)
  let u := extendPath T hT (A.realization 3)
  have hs : HasFDerivAt (fun y ↦ E y (u t))
      (fieldFDeriv P (A.pointField ⟨t,ht⟩) (coveringMap P z)) z := by
    have h := ((coverField_contDiff P (A.pointField ⟨t,ht⟩)
      (A.pointField_smooth ⟨t,ht⟩)).differentiable (by simp) z).hasFDerivAt
    rw [coverField_fderiv] at h
    simpa only [E,u,extendPath,projIcc_of_mem hT ht,pointField,coveringMap] using h
  have hc : ContinuousAt (fun y ↦ E y u') z :=
    ((representative_continuous P u').comp (coveringMap_isOpenQuotient P).continuous).continuousAt
  exact Euler.BoundedEvaluation.hasFDerivAt E (sobolevEmbeddingConstant P 3)
    (fun y ↦ pointEvaluation_norm_le P (coveringMap P y)) u u' t z hd _ hs hc

end Euler.AllOrderCorrectionData.FieldTower

namespace Euler.AllOrderDriftCorrection.ExactLiftedPacket

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.AllOrderCorrectionData
  Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation Euler.SobolevCoefficientPressure
  Euler.CorrectionResidualCancellation Euler.MetricTransport Euler.LiftedWeakDerivative
  Euler.VolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T} {A : Data P T} {B : Budget P hT A}
  (S : ExactLiftedPacket P hT A B)

/-- The covering-space velocity of an exact lifted packet. -/
@[expose] def rawVelocity : ℝ × LiftTangent → ℝ^3 := S.velocity.rawField hT.le
/-- The covering-space pressure of an exact lifted packet. -/
@[expose] def rawPressure : ℝ × LiftTangent → ℝ^3 := S.pressure.rawField hT.le

/-- The covering-space velocity is jointly Fréchet differentiable at interior times. -/
theorem rawVelocity_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (z : LiftTangent) :
    HasFDerivAt S.rawVelocity
      (((toSpanSingleton ℝ (S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z))).comp
          (fst ℝ ℝ LiftTangent)) +
        (fieldFDeriv P (S.velocity.pointField ⟨t,ht.1.le,ht.2.le⟩) (coveringMap P z)).comp
          (snd ℝ ℝ LiftTangent)) (t,z) := by
  let u' := restrictOperator P (by omega : 3 ≤ 6)
    (-nonlinearity P (A.atOrder P 6) le_rfl ⟨t,ht.1.le,ht.2.le⟩
      (S.velocity.realization 7 ⟨t,ht.1.le,ht.2.le⟩) -
      coefficientSobolevOperator P (A.metric.jet 6 ⟨t,ht.1.le,ht.2.le⟩)
        (S.pressure.realization 6 ⟨t,ht.1.le,ht.2.le⟩))
  have hd : HasDerivAt (extendPath T hT.le (S.velocity.realization 3)) u' t := by
    have h := (restrictOperator P (by omega : 3 ≤ 6)).hasFDerivAt.comp_hasDerivAt t
      (S.equation 6 le_rfl t ht)
    have he : (fun r ↦ restrictOperator P (by omega : 3 ≤ 6)
        (extendPath T hT.le (S.velocity.realization 6) r)) =
        extendPath T hT.le (S.velocity.realization 3) := by
      funext r
      exact S.velocity.restrict_realization (by omega : 3 ≤ 6) _
    change HasDerivAt (fun r ↦ restrictOperator P (by omega : 3 ≤ 6)
      (extendPath T hT.le (S.velocity.realization 6) r)) u' t at h
    rwa [he] at h
  have hv : pointEvaluation P (coveringMap P z) u' =
      S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z) := by
    have h := (pointEvaluation P (coveringMap P z)).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt
        (fun r ↦ S.velocity.pointField (projIcc 0 T hT.le r) (coveringMap P z)) _ t at h
    exact h.unique (S.pointField_hasDerivAt (coveringMap P z) t ht)
  have h := S.velocity.rawField_hasFDerivAt hT.le t ⟨ht.1.le,ht.2.le⟩ u' hd z
  rw [hv] at h
  exact h

/-- The normalized equation written through the full Fréchet derivative of the covering-space
velocity, as needed for the change to physical coordinates. -/
theorem raw_normalized_equation (t : ℝ) (ht : t ∈ Ioo 0 T) (z : LiftTangent) :
    fderiv ℝ S.rawVelocity (t,z) (1,0) +
      (A.linear.coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z)
      (S.rawVelocity (t,z)) +
      fderiv ℝ S.rawVelocity (t,z) (0,transportDirection A.κ A.direction (S.rawVelocity (t,z))) +
      (∑ i : Fin 3, (S.rawVelocity (t,z)) i •
        ((A.quadratic i).coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z)
          (S.rawVelocity (t,z))) +
      (A.metric.coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z)
        (S.rawPressure (t,z)) = 0 := by
  rw [(S.rawVelocity_hasFDerivAt t ht z).fderiv]
  simpa only [rawVelocity,rawPressure,FieldTower.rawField,projIcc_of_mem hT.le ⟨ht.1.le,ht.2.le⟩,
    add_apply,comp_apply,toSpanSingleton_apply,coe_fst',coe_snd',one_smul,zero_smul,map_zero,
    zero_add,add_zero] using S.pointwise_equation ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z)

end Euler.AllOrderDriftCorrection.ExactLiftedPacket
