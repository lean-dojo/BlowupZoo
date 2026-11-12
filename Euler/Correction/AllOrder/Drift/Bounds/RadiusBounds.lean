/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.AllOrder.Drift.Correction
import Euler.Analysis.Gevrey.Norms.Restrictions.RadiusReduction

/-!
# Correction bounds at a fixed radius

The Gevrey radius of the drift-aware budget stays between half of its initial value and that value.
At the fixed quarter radius `initialRadius / 4`, the correction and its first derivatives are
bounded by the target error converted from metric energy to the H⁶ word norm. One extra derivative
costs the reciprocal initial radius, in all four coordinate directions at once.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open Set Finset Euler.CylinderSobolevSpace Euler.AllOrderCorrectionData Euler.CorrectionEnergyData
  Euler.CorrectionEnergyMajorants Euler.GevreyMetricEstimate Euler.GevreyRadiusReduction
  Euler.SobolevGevreyOperators

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The fixed radius retained for the correction, its pressure, and its time derivative. -/
@[expose] def Budget.reducedRadius (B : Budget period hT A) : ℝ := B.initialRadius/4

/-- The target-error envelope converted from metric energy to the fixed H⁶ word norm. -/
@[expose] def Budget.correctionSize (B : Budget period hT A) : ℝ :=
  metricAmplification B.metric.c*(B.delta/2)

/-- The growth coefficient of the budget is positive. -/
private theorem Budget.growth_pos (B : Budget period hT A) : 0 < B.growthCoefficient :=
  (combinedConstant_pos period (B.spatial 6 le_rfl).full
    (A.metricBudget period hT.le B.metric 7)).trans_le (B.growth_bound 6 le_rfl)

/-- The radius at every time lies between half the initial radius and the initial radius. -/
theorem Budget.radius_bounds (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.initialRadius/2 ≤ B.radius t ∧ B.radius t ≤ B.initialRadius := by
  have hG := (B.growth_pos period).le
  have hd := (B.spatial 6 le_rfl).drift_nonneg
  have hδ := B.delta_pos.le
  have hs : 0 ≤ 2*B.growthCoefficient*((B.spatial 6 le_rfl).drift+B.delta) := by positivity
  have ht := mul_le_mul_of_nonneg_left t.property.2 hs
  have hzero := mul_nonneg hs t.property.1
  rw [B.radius_eq 6 le_rfl t]
  constructor <;> linarith [B.decay 6 le_rfl]

/-- The reduced radius is positive. -/
theorem Budget.reducedRadius_pos (B : Budget period hT A) : 0 < B.reducedRadius period := by
  exact div_pos B.radius_pos (by norm_num)

/-- The reduced radius is at most half of the radius at every time. -/
theorem Budget.reducedRadius_le_half (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.reducedRadius period ≤ B.radius t/2 := by
  have h := (B.radius_bounds period t).1
  dsimp [Budget.reducedRadius]
  linarith

/-- The converted target error is nonnegative. -/
private theorem Budget.correctionSize_nonneg (B : Budget period hT A) :
    0 ≤ B.correctionSize period := by
  have hμ := metricAmplification_one_le B.metric.c_pos
  have hδ := B.delta_pos.le
  dsimp [Budget.correctionSize]
  positivity

/-- At every finite cutoff, the weighted norm of the common correction is at most
`correctionSize`. -/
private theorem Budget.fieldTower_weightedNorm_delta (B : Budget period hT A)
    (s N : ℕ) (hN : N + 6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.radius t) ((B.fieldTower period).realization s t) ≤
      B.correctionSize period := by
  have hv : value period ((B.fieldTower period).realization s t) =
      value period (B.solution period (N+6) (by omega) t) := by
    rw [(B.fieldTower period).value_eq]
    exact (B.solution_value_common period (N+6) (by omega) t).symm
  rw [weightedNorm_unique period 6 N (B.radius t) _ _ hv hN (by omega)]
  have h := weightedNorm_le_energy period N (by omega : N+6 ≤ (N+6)+1) (B.radius t)
    ((B.spatial (N+6) (by omega)).full.radius_pos t) (B.metric.operatorPath period t)
    (B.solution period (N+6) (by omega) t) B.metric.c B.metric.c_pos
    (B.metric.operator_coercive period t)
  exact h.trans (mul_le_mul_of_nonneg_left
    (B.solution_energy period (N+6) (by omega) N (by omega) (by omega) t).2
    (zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)))

/-- The correction estimate holds at the fixed quarter `initialRadius / 4` of the initial radius
on the whole time interval. -/
theorem Budget.fieldTower_reducedNorm (B : Budget period hT A)
    (s N : ℕ) (hN : N + 6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period)
      ((B.fieldTower period).realization s t) ≤ B.correctionSize period := by
  have hr : B.reducedRadius period ≤ B.radius t := by
    have hh := B.reducedRadius_le_half period t
    have hp := (B.spatial 6 le_rfl).full.radius_pos t
    linarith
  exact (weightedNorm_mono_radius period 6 N (B.reducedRadius_pos period).le hr _).trans
    (B.fieldTower_weightedNorm_delta period s N hN t)

/-- One extra derivative costs the factor `8 / initialRadius`, simultaneously in all four
coordinate derivatives. -/
theorem Budget.fieldTower_reducedDerivativeNorm (B : Budget period hT A)
    (s N : ℕ) (hN : N + 6 ≤ s) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, weightedNorm period 6 N (B.reducedRadius period)
      (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t))) ≤
      (8/B.initialRadius)*B.correctionSize period := by
  have hR := (B.spatial 6 le_rfl).full.radius_pos t
  have hfrac : 4/B.radius t ≤ 8/B.initialRadius := by
    apply (div_le_div_iff₀ hR B.radius_pos).mpr
    linarith [(B.radius_bounds period t).1]
  calc
    _ ≤ ∑ i : Fin 4, weightedNorm period 6 N (B.radius t/2)
        (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t)) := by
      exact sum_le_sum fun i _ ↦ weightedNorm_mono_radius period 6 N
        (B.reducedRadius_pos period).le (B.reducedRadius_le_half period t) _
    _ ≤ (4/B.radius t)*weightedNorm period 6 (N+1) (B.radius t)
        ((B.fieldTower period).realization (s+1) t) :=
      weightedNorm_derivative_half period 6 N hN (B.radius t) hR _
    _ ≤ (4/B.radius t)*B.correctionSize period :=
      mul_le_mul_of_nonneg_left (B.fieldTower_weightedNorm_delta period (s+1) (N+1) (by omega) t)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (B.correctionSize_nonneg period)

/-- The scalar residual budget is at most `δ / 4`, by the smallness condition `small`. -/
theorem Budget.residual_le_delta (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    (B.spatial q hq).full.residual ≤ B.delta/4 := by
  have he : 1 ≤ Real.exp (3*B.growthCoefficient*T) :=
    Real.one_le_exp_iff.mpr (by have hG := (B.growth_pos period).le; positivity)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (B.spatial q hq).full.residual by
      have := (B.spatial q hq).full.residual_pos; positivity)
  have hs := B.small q hq
  linarith

end Euler.AllOrderDriftCorrection
