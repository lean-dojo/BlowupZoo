/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.SourceData
public import Euler.Packets.Correction.Metric.Time

/-!
# The inverse-metric budget

The energy estimate for the correction uses the inverse metric `K = FᵀF` as a multiplier. Its
time derivative, symmetry, coercivity and inverse identity come from the deformation, and
`sourceMetricBudget` packages them as a `MetricBudget` at every Sobolev order. Its bounds are the
sup norms of `K` and of its time derivative, and the norm of its first translation derivative.
The sup norms are at most `‖F‖²` and `2‖F‖‖F_t‖`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set Euler.PacketCylinderField Euler.AllOrderCorrectionData Euler.CorrectionEnergyData
  Euler.RegularizedMetricPaths Euler.VolterraConvolution Euler.LpCylinderRectangular
  Euler.MeanCoefficients Euler.PacketProfileRecursion
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]

/-- The operator path of the inverse metric tower is the path of the inverse metric coefficient. -/
private theorem inverseMetric_operatorPath_eq :
    metricOperatorPath P D.T (inverseMetricTower D P).coefficient
      (Coefficient.toCoefficientTower_operator_continuous P (inverseMetricCoefficient D)) =
          fullPathMap P (inverseMetricCoefficient D).path := by rfl

/-- The inverse metric operator is differentiable in time at interior times. -/
theorem inverseMetric_operator_hasDerivAt (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt (extendPath D.T D.T_pos.le
      (metricOperatorPath P D.T (inverseMetricTower D P).coefficient
        (Coefficient.toCoefficientTower_operator_continuous P (inverseMetricCoefficient D))))
      (extendPath D.T D.T_pos.le (inverseMetricDerivativePath D P) t) t := by
  rw [inverseMetric_operatorPath_eq]
  have h := (inverseMetric_operator_hasDerivWithinAt D P
    ⟨t, ⟨ht.1.le, ht.2.le⟩⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [extendPath, projIcc_of_mem D.T_pos.le ⟨ht.1.le, ht.2.le⟩] using h

/-- The sup norm of the inverse metric. -/
@[expose] def inverseMetricBound : ℝ := ‖(inverseMetricCoefficient D).path‖

/-- The norm of the first translation derivative of the inverse metric. -/
@[expose] def inverseMetricFirstBound : ℝ :=
  ‖iteratedFDeriv ℝ 1 (translateCoefficientPath (inverseMetricCoefficient D).path) 0‖

/-- The sup norm of the time derivative of the inverse metric. -/
@[expose] def inverseMetricTimeBound : ℝ := ‖(inverseMetricTimeCoefficient D).path‖

/-- The inverse metric is bounded by `‖F‖²`. -/
theorem inverseMetricBound_le : inverseMetricBound D ≤ ‖D.F.field‖^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg ‖D.F.field‖)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (sq_nonneg ‖D.F.field‖)).2
  intro x
  rw [inverseMetricCoefficient_apply]
  have hF : ‖D.F.field t x‖ ≤ ‖D.F.field‖ :=
    ((D.F.field t).norm_coe_le_norm x).trans (D.F.field.norm_coe_le_norm t)
  calc
    _ ≤ ‖(D.F.field t x).adjoint‖*‖D.F.field t x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖D.F.field t x‖*‖D.F.field t x‖ := by norm_num
    _ ≤ ‖D.F.field‖*‖D.F.field‖ := mul_le_mul hF hF (norm_nonneg _) (norm_nonneg _)
    _ = _ := (pow_two _).symm

/-- The time derivative of the inverse metric is bounded by `2‖F‖‖F_t‖`. -/
theorem inverseMetricTimeBound_le :
    inverseMetricTimeBound D ≤ 2*‖D.F.field‖*‖D.F₁.field‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  rw [inverseMetricTimeCoefficient_apply]
  have hF : ‖D.F.field t x‖ ≤ ‖D.F.field‖ :=
    ((D.F.field t).norm_coe_le_norm x).trans (D.F.field.norm_coe_le_norm t)
  have hF₁ : ‖D.F₁.field t x‖ ≤ ‖D.F₁.field‖ :=
    ((D.F₁.field t).norm_coe_le_norm x).trans (D.F₁.field.norm_coe_le_norm t)
  calc
    _ ≤ ‖(D.F₁.field t x).adjoint.comp (D.F.field t x)‖ +
        ‖(D.F.field t x).adjoint.comp (D.F₁.field t x)‖ := norm_add_le _ _
    _ ≤ ‖(D.F₁.field t x).adjoint‖*‖D.F.field t x‖ +
        ‖(D.F.field t x).adjoint‖*‖D.F₁.field t x‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖D.F₁.field t x‖*‖D.F.field t x‖ + ‖D.F.field t x‖*‖D.F₁.field t x‖ := by norm_num
    _ ≤ ‖D.F₁.field‖*‖D.F.field‖ + ‖D.F.field‖*‖D.F₁.field‖ :=
      add_le_add (mul_le_mul hF₁ hF (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hF hF₁ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The source inverse metric supplies every field of the metric budget at every finite Sobolev
order. -/
@[expose] def sourceMetricBudget (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    MetricBudget P D.T D.T_pos.le ((correctionData D P κ hκ Z G).atOrder P (q+1)) where
  metric := (inverseMetricTower D P).coefficient
  continuous := Coefficient.toCoefficientTower_operator_continuous P (inverseMetricCoefficient D)
  derivative := inverseMetricDerivativePath D P
  hasDeriv := inverseMetric_operator_hasDerivAt D P
  c := D.inverseBound⁻¹
  c_pos := inv_pos.mpr D.inverseBound_pos
  symmetric t x v w := inverseMetric_symmetric D t x.1 v w
  coercive t x v := inverseMetric_coercive D t x.1 v
  inverse t x v := inverseMetricTower_inverse D P t x v
  bound := inverseMetricBound D
  first := inverseMetricFirstBound D
  time := inverseMetricTimeBound D
  bound_nonneg := norm_nonneg _
  first_nonneg := norm_nonneg _
  time_nonneg := norm_nonneg _
  bound_le t := (inverseMetricCoefficient D).path.norm_coe_le_norm t
  first_le _ := le_rfl
  time_le t := inverseMetricDerivativePath_norm D P t

/-- The metric budget for correction data built from two packet fields. -/
@[expose] def sourceMetricBudgetOfFields (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) (q : ℕ) :
    MetricBudget P D.T D.T_pos.le
      ((correctionDataOfFields D P κ hκ Z G).atOrder P (q+1)) :=
  sourceMetricBudget D P κ hκ Z.toFieldTower G.toFieldTower q

end Euler.PacketCorrectionCoefficients
