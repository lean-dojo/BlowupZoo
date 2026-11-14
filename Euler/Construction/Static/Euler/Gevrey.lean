/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Regularity
public import Euler.Construction.Static.Euler.WeightedBounds
public import Euler.Analysis.Fields.Tower.Graph.Gevrey
import Euler.Analysis.Smooth.TimeField.Amplitude.Bounds

/-!
# Gevrey bounds of the local solution

The local velocity and its time derivative have factorial jet bounds
`‖Dⁿ·‖ ≤ size · outputRadius(R)ⁿ (n!)²`, both as sup bounds of the coefficient paths and as `L²`
bounds of the fields at each time. The weighted norms of `WeightedBounds` pass through the graph
restriction `θ = 0` at the cost `graphCost P R`, and the time rescaling divides by powers of `ε`.
All constants depend only on `P`, `C`, `R`, not on the datum realizing the bounds.

## Main definitions

* `coverRadius`: the radius `‖Φ⁻¹‖ / retainedRadius R` lost by passing from weighted cylinder norms
  to spatial derivatives, where `Φ` is the cylinder coordinate equivalence
* `outputRadius`: the output Gevrey radius `1 + 4·coverRadius R`
* `graphCost`: the graph restriction cost `1 + C_emb(P, 3) + √(2/P + 2P)(1 + coverRadius R)`, which
  dominates both the sup and the `L²` trace constants
* `outputVelocitySize`: the velocity size `graphCost · (2·mixedAmplitude + baseErrorFactor)`
* `outputDerivativeSize`: the time-derivative size `ε⁻¹ · graphCost · staticTimeCost`
* `localDerivativeField`: the rescaled time derivative at time `t` as a smooth `L²` field

## Main results

* `unitVelocityCoefficient_graph`: the unit velocity coefficient is the graph coefficient of the
  exact velocity tower
* `unitDerivativeCoefficient_graph`: the unit derivative coefficient is the graph coefficient of the
  time-derivative tower
* `velocityCoefficient_bound`: sup jet bound `‖Dⁿ v‖ ≤ outputVelocitySize · outputRadiusⁿ (n!)²` of
  the velocity coefficient
* `localField_bound`: `L²` jet bound of the local velocity field with size `outputVelocitySize` and
  radius `outputRadius`
* `localDerivativeField_bound`: `L²` jet bound of the local time-derivative field with size
  `outputDerivativeSize` and radius `outputRadius`

## Implementation notes

The `private local instance` lines only speed up instance search for the multilinear map spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.Static

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection Euler.CylinderCoordinates
  Euler.CylinderSobolevSpace Euler.PacketCylinderField
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) :=
  inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- The radius `‖Φ⁻¹‖ / retainedRadius R` lost by passing from weighted cylinder norms to spatial
derivatives, where `Φ` is the cylinder coordinate equivalence. -/
def coverRadius (R : ℝ) : ℝ := ‖coordinateEquiv.symm.toContinuousLinearMap‖*(retainedRadius R)⁻¹

/-- The output Gevrey radius `1 + 4·coverRadius R`. -/
def outputRadius (R : ℝ) : ℝ := 1+4*coverRadius R

/-- The cover radius is nonnegative. -/
private theorem coverRadius_nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ coverRadius R :=
  mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (retainedRadius_pos R hR).le)

/-- The output radius is positive. -/
theorem outputRadius_pos (R : ℝ) (hR : 0 ≤ R) : 0 < outputRadius R := by
  have h := coverRadius_nonneg R hR
  unfold outputRadius
  positivity

variable (P : ℝ) [Fact (0 < P)]

/-- The graph restriction cost `1 + C_emb(P, 3) + √(2/P + 2P)(1 + coverRadius R)`, which
dominates both the sup and the `L²` trace constants. -/
def graphCost (R : ℝ) : ℝ :=
  1+sobolevEmbeddingConstant P 3+Real.sqrt (2/P+2*P)*(1+coverRadius R)

/-- The velocity size `graphCost · (2·mixedAmplitude + baseErrorFactor)`. -/
def outputVelocitySize (C R : ℝ) : ℝ :=
  graphCost P R*(2*mixedAmplitude P C R+baseErrorFactor)

/-- The time-derivative size `ε⁻¹ · graphCost · staticTimeCost`. -/
def outputDerivativeSize (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : ℝ :=
  (amplitude P C R hC hR)⁻¹*graphCost P R*staticTimeCost P R

/-- The graph cost is nonnegative. -/
private theorem graphCost_nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ graphCost P R := by
  have h₁ := sobolevEmbeddingConstant_nonneg P 3
  have h₂ := coverRadius_nonneg R hR
  unfold graphCost
  positivity

/-- The velocity size is nonnegative. -/
theorem outputVelocitySize_nonneg (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ outputVelocitySize P C R :=
  mul_nonneg (graphCost_nonneg P R hR)
    (add_nonneg
        (mul_nonneg (by norm_num) (mixedAmplitude_nonneg P C R hC hR)) baseErrorFactor_nonneg)

/-- The time-derivative size is nonnegative. -/
theorem outputDerivativeSize_nonneg (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ outputDerivativeSize P C R hC hR := by
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (amplitude_pos P C R hC hR).le)
    (graphCost_nonneg P R hR)) (staticTimeCost_nonneg P R hR)

/-- The graph cost dominates the order-three Sobolev embedding constant. -/
private theorem graphCost_embedding (R : ℝ) (hR : 0 ≤ R) :
    sobolevEmbeddingConstant P 3 ≤ graphCost P R := by
  have h := mul_nonneg (Real.sqrt_nonneg (2/P+2*P))
    (add_nonneg zero_le_one (coverRadius_nonneg R hR))
  unfold graphCost
  linarith

/-- The graph cost dominates the `L²` trace constant. -/
private theorem graphCost_trace (R : ℝ) :
    Real.sqrt (2/P+2*P)*(1+coverRadius R) ≤ graphCost P R := by
  have h := sobolevEmbeddingConstant_nonneg P 3
  unfold graphCost
  linarith

variable (u : SmoothL2Field ℝ^3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
  (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The unit velocity coefficient is the graph coefficient of the exact velocity tower. -/
private theorem unitVelocityCoefficient_graph (t : Icc (0 : ℝ) 1) (x : ℝ^3) :
    (unitVelocityCoefficient P u C R hC hR hu hdiv).field t x =
      (exactPacket P u C R hC hR hu hdiv).velocity.zeroGraphCoefficient.field t x := by
  rw [unitVelocityCoefficient_apply, FieldTower.zeroGraphCoefficient_apply,
      FieldTower.zeroGraphField_apply]
  simp only [Euler.Constant.velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,
    projIcc_of_mem zero_le_one t.property]

/-- The unit derivative coefficient is the graph coefficient of the time-derivative tower. -/
private theorem unitDerivativeCoefficient_graph (t : Icc (0 : ℝ) 1) (x : ℝ^3) :
    (unitDerivativeCoefficient P u C R hC hR hu hdiv).field t x =
      ((correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower P).zeroGraphCoefficient.field t
        x := by
  change ((Field.zero P 1).smul (amplitude P C R hC hR)).toSmoothTimeField.field t (x,0)+_=_
  rw [Field.toSmoothTimeField_apply]
  change amplitude P C R hC hR • (0 : ℝ^3)+_=_
  rw [smul_zero,zero_add]
  rfl

/-- The rescaled time derivative at time `t` as a smooth `L²` field. -/
@[expose] def localDerivativeField (t : Icc (0 : ℝ) (amplitude P C R hC hR)) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.mapField (((amplitude P C R hC hR)⁻¹)^2 • ContinuousLinearMap.id ℝ ℝ^3)
    (((correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower P).zeroGraphField
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t))

/-- `localDerivativeField` evaluates to the derivative coefficient. -/
theorem localDerivativeField_apply (t : Icc (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    (localDerivativeField P u C R hC hR hu hdiv t).field x =
      (derivativeCoefficient P u C R hC hR hu hdiv).field t x := by
  let st := Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t
  change ((amplitude P C R hC hR)⁻¹)^2 •
      (((correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower P).zeroGraphField st).field x =
    ((amplitude P C R hC hR)⁻¹)^2 •
      (unitDerivativeCoefficient P u C R hC hR hu hdiv).field st x
  have he := unitDerivativeCoefficient_graph P u C R hC hR hu hdiv st x
  rw [FieldTower.zeroGraphCoefficient_apply] at he
  exact congrArg (fun v : ℝ^3 ↦ ((amplitude P C R hC hR)⁻¹)^2 • v) he.symm

/-- Sup jet bound `‖Dⁿ v‖ ≤ outputVelocitySize · outputRadiusⁿ (n!)²` of the velocity
coefficient. -/
theorem velocityCoefficient_bound (n : ℕ) :
    letI : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖(velocityCoefficient P u C R hC hR hu hdiv).jet n‖ ≤
      outputVelocitySize P C R*(outputRadius R)^n*(n.factorial : ℝ)^2 := by
  have hV : 0 ≤ 2*mixedAmplitude P C R+baseErrorFactor :=
    add_nonneg (mul_nonneg (by norm_num) (mixedAmplitude_nonneg P C R hC hR)) baseErrorFactor_nonneg
  have he := (amplitude_pos P C R hC hR).le
  have hunit := (exactPacket P u C R hC hR hu hdiv).velocity.zeroGraphCoefficient_bound
    (retainedRadius R) (amplitude P C R hC hR*(2*mixedAmplitude P C R+baseErrorFactor))
    (retainedRadius_pos R hR) (mul_nonneg he hV) (exact_weighted P u C R hC hR hu hdiv) n
  rw [← SmoothTimeField.jet_eq_of_field_eq _ _
      (unitVelocityCoefficient_graph P u C R hC hR hu hdiv) n] at hunit
  have h := (Euler.TimeRescaling.coefficient_jet_norm (amplitude P C R hC hR)
    (amplitude_pos P C R hC hR) (unitVelocityCoefficient P u C R hC hR hu hdiv) n).trans
    (mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr he))
  have hi : (amplitude P C R hC hR)⁻¹*amplitude P C R hC hR=1 :=
    inv_mul_cancel₀ (amplitude_pos P C R hC hR).ne'
  apply h.trans
  calc
    _ = (sobolevEmbeddingConstant P 3*(2*mixedAmplitude P C R+baseErrorFactor))*
        (coverRadius R)^n*(n.factorial : ℝ)^2 := by
      unfold coverRadius
      calc
        _ = ((amplitude P C R hC hR)⁻¹*amplitude P C R hC hR)*
          ((sobolevEmbeddingConstant P 3*(2*mixedAmplitude P C R+baseErrorFactor))*
            (‖coordinateEquiv.symm.toContinuousLinearMap‖*(retainedRadius R)⁻¹)^n*(n.factorial :
                ℝ)^2) := by ring
        _ = _ := by rw [hi,one_mul]
    _ ≤ _ := Euler.Gevrey.jet_envelope_mono (outputVelocitySize_nonneg P C R hC hR)
      (coverRadius_nonneg R hR) (mul_le_mul_of_nonneg_right (graphCost_embedding P R hR) hV)
      (by have hc := coverRadius_nonneg R hR; unfold outputRadius; linarith) n

/-- `L²` jet bound of the local velocity field with size `outputVelocitySize` and radius
`outputRadius`. -/
theorem localField_bound (t : Icc (0 : ℝ) (amplitude P C R hC hR)) :
    (localField P u C R hC hR hu hdiv t).HasJetBound (outputVelocitySize P C R)
    (outputRadius R) := by
  have hV : 0 ≤ 2*mixedAmplitude P C R+baseErrorFactor :=
    add_nonneg (mul_nonneg (by norm_num) (mixedAmplitude_nonneg P C R hC hR)) baseErrorFactor_nonneg
  have he := (amplitude_pos P C R hC hR).le
  have hunit := (exactPacket P u C R hC hR hu hdiv).velocity.zeroGraphField_bound
    (retainedRadius R) (amplitude P C R hC hR*(2*mixedAmplitude P C R+baseErrorFactor))
    (retainedRadius_pos R hR) (exact_weighted P u C R hC hR hu hdiv)
    (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t)
  have h := Euler.TimeRescaling.mapField_hasJetBound (amplitude P C R hC hR)⁻¹
    (inv_nonneg.mpr he) _ _ _ hunit
  have hi : (amplitude P C R hC hR)⁻¹*amplitude P C R hC hR=1 :=
    inv_mul_cancel₀ (amplitude_pos P C R hC hR).ne'
  have ha : (amplitude P C R hC hR)⁻¹*
      (Real.sqrt
          (2/P+2*P)*(amplitude P C R hC hR*(2*mixedAmplitude P C R+baseErrorFactor))*(1+coverRadius
              R)) =
      (Real.sqrt (2/P+2*P)*(1+coverRadius R))*(2*mixedAmplitude P C R+baseErrorFactor) := by
    calc
      _ = ((amplitude P C R hC hR)⁻¹*amplitude P C R hC hR)*
        ((Real.sqrt (2/P+2*P)*(1+coverRadius R))*(2*mixedAmplitude P C R+baseErrorFactor)) := by
            linarith
      _ = _ := by rw [hi,one_mul]
  change (localField P u C R hC hR hu hdiv t).HasJetBound
    ((amplitude P C R hC hR)⁻¹*(Real.sqrt (2/P+2*P)*
      (amplitude P C R hC hR*(2*mixedAmplitude P C R+baseErrorFactor))*(1+coverRadius R)))
    (4*coverRadius R) at h
  rw [ha] at h
  exact h.mono (by have hc := coverRadius_nonneg R hR; positivity)
    (mul_nonneg (by norm_num) (coverRadius_nonneg R hR))
    (mul_le_mul_of_nonneg_right (graphCost_trace P R) hV)
    (by unfold outputRadius; linarith)

/-- `L²` jet bound of the local time-derivative field with size `outputDerivativeSize` and radius
`outputRadius`. -/
theorem localDerivativeField_bound (t : Icc (0 : ℝ) (amplitude P C R hC hR)) :
    (localDerivativeField P u C R hC hR hu hdiv t).HasJetBound
      (outputDerivativeSize P C R hC hR) (outputRadius R) := by
  have he := (amplitude_pos P C R hC hR).le
  have hT := staticTimeCost_nonneg P R hR
  have hunit :=
    ((correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower P).zeroGraphField_bound
    (retainedRadius R) (amplitude P C R hC hR*staticTimeCost P R)
    (retainedRadius_pos R hR) (time_weighted P u C R hC hR hu hdiv)
    (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t)
  have h := Euler.TimeRescaling.mapField_hasJetBound (((amplitude P C R hC hR)⁻¹)^2)
    (sq_nonneg _) _ _ _ hunit
  have hi : (amplitude P C R hC hR)⁻¹*amplitude P C R hC hR=1 :=
    inv_mul_cancel₀ (amplitude_pos P C R hC hR).ne'
  have ha : ((amplitude P C R hC hR)⁻¹)^2*
      (Real.sqrt (2/P+2*P)*(amplitude P C R hC hR*staticTimeCost P R)*(1+coverRadius R)) =
      (amplitude P C R hC hR)⁻¹*(Real.sqrt (2/P+2*P)*(1+coverRadius R))*staticTimeCost P R := by
    calc
      _ = ((amplitude P C R hC hR)⁻¹*amplitude P C R hC hR)*
        ((amplitude P C R hC hR)⁻¹*(Real.sqrt (2/P+2*P)*(1+coverRadius R))*staticTimeCost P R) := by
            linarith
      _ = _ := by rw [hi,one_mul]
  change (localDerivativeField P u C R hC hR hu hdiv t).HasJetBound
    (((amplitude P C R hC hR)⁻¹)^2*(Real.sqrt (2/P+2*P)*
      (amplitude P C R hC hR*staticTimeCost P R)*(1+coverRadius R)))
    (4*coverRadius R) at h
  rw [ha] at h
  exact h.mono (by have hc := coverRadius_nonneg R hR; positivity)
    (mul_nonneg (by norm_num) (coverRadius_nonneg R hR))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (graphCost_trace P R) (inv_nonneg.mpr he)) hT)
    (by unfold outputRadius; linarith)

end Euler.Static
