/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Small.Bounds

/-!
# Budgets for a small static correction

For a small smooth datum with the identity metric, every field and coefficient estimate of the
all-order correction follows from the datum's order-six word bound. The spatial budget has pressure
constant `pressureBound`, unit background bounds and zero coefficient bounds, and the drift is
`4 ε C`. Its combined energy constant is the fixed `growth P`, and the amplitude is the explicit
`scale`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.SmallCorrection

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.AllOrderCorrectionData
  Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants Euler.ConstantCorrection
  Euler.SobolevGevreyOperators Euler.SobolevDriftNorm Euler.SobolevTransport
  Euler.GevreyGrowthCoefficient Euler.GevreyMetricEstimate Euler.NonlinearEnergyConstants

variable {P : ℝ} [Fact (0 < P)] {raw : VectorField}
  (G : Field P 1 raw) {C R : ℝ} (hG : G.WordBound 6 R C 0)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (S : Scale P C R (residualCost P C R))

/-- The spatial budget of the small datum at order `q + 2`. -/
@[expose] def spatialBudget (q : ℕ) (hq : 6 ≤ q) :
    SpatialBudget P (by omega : 6 ≤ (q+1)+1)
      ((input G S.value).atOrder P ((q+1)+1)) (q-4) (S.radius P) where
  Rc := 0
  M := pressureBound
  B := 1
  B0 := 1
  B1 := 1
  A0 := 0
  A2 := 0
  residual := S.value^2*residualCost P C R
  Rc_nonneg := le_rfl
  M_one_le := pressureBound_one_le
  B_nonneg := zero_le_one
  B0_nonneg := zero_le_one
  B1_nonneg := zero_le_one
  A0_nonneg := le_rfl
  A2_nonneg := le_rfl
  residual_pos := mul_pos (sq_pos_of_pos S.positive) (residualCost_pos P C R hR)
  radius_pos := S.radius_pos P hC hR
  inverse_five _ := (identity_pressure P ((q+1)+1) (by omega)).1
  inverse_six _ := (identity_pressure P ((q+1)+1) (by omega)).2
  radius_small _ := by simp only [mul_zero,zero_le_one]
  metric_derivatives _ l hl _ := by
    change Euler.H6Pressure.coefficientBlock P
      (jet P (ContinuousLinearMap.id ℝ ℝ^3) ((q+1)+1)) 6 l ≤ 0^l*(l.factorial : ℝ)^2
    rw [jet_positive_coefficientBlock P _ _ _ l (by omega)]
    positivity
  metric_base _ r _ := identity_base P ((q+1)+1) r
  background t := by
    have h := (scaled_word G hG S.value S.positive.le).toFieldTower_weightedNorm_le_two
      hR (mul_nonneg S.positive.le hC) (((q+1)+1)+1) (q-4) (by omega)
      (S.radius P t) (S.radius_pos P hC hR t) (S.radius_small P hC hR t) t
    exact h.trans (by simpa only [mul_assoc] using S.background)
  background_derivative t := by
    have h := (scaled_word G hG S.value S.positive.le).toFieldTower_weightedDerivativeNorm_le_twelve
      hR (mul_nonneg S.positive.le hC) ((q+1)+1) (q-4) (by omega)
      (S.radius P t) (S.radius_pos P hC hR t) (S.radius_small P hC hR t) t
    exact h.trans (by simpa only [mul_assoc] using S.derivative)
  linear _ := (jet_zero_weightedCoefficient P _ _ _ _).le
  quadratic _ := by
    change (∑ _i : Fin 3, weightedCoefficient P (jet P (0 : ℝ^3 →L[ℝ] ℝ^3) ((q+1)+1))
      6 (q-4) _) ≤ 0
    simp only [jet_zero_weightedCoefficient,Finset.sum_const_zero,le_refl]
  residual_bound t := residual_weighted G hG hC hR S.value S.positive.le
    ((q+1)+1) (q-4) (by omega) (S.radius P t)
    (S.radius_pos P hC hR t) (S.radius_small P hC hR t) t

/-- The drift-aware budget of the small datum, with drift `4 ε C = 2 · 2 ε C`. -/
@[expose] def driftBudget (q : ℕ) (hq : 6 ≤ q) :
    Euler.DriftCorrectionBudget.Budget P (by omega : 6 ≤ (q+1)+1)
      ((input G S.value).atOrder P ((q+1)+1)) (q-4) (S.radius P) where
  full := spatialBudget G hG hC hR S q hq
  drift := 4*S.value*C
  drift_nonneg := by have hv := S.positive; positivity
  drift_bound t := by
    have hh := weightedDriftNorm_velocityMap_le P 6 (q-4) (S.radius P t)
      (S.radius_pos P hC hR t) (velocityComponents 1 (0 : ℝ^3))
      (velocityComponents_norm 1 (0 : ℝ^3) (by norm_num) (by simp))
      ((G.smul S.value).toFieldTower.realization (((q+1)+1)+1) t)
    have hb := (scaled_word G hG S.value S.positive.le).toFieldTower_weightedNorm_le_two
      hR (mul_nonneg S.positive.le hC) (((q+1)+1)+1) (q-4) (by omega)
      (S.radius P t) (S.radius_pos P hC hR t) (S.radius_small P hC hR t) t
    exact hh.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

/-- The combined energy constant of the small budget is `growth P`. -/
private theorem driftBudget_growth (q : ℕ) (hq : 6 ≤ q) :
    combinedConstant P (driftBudget G hG hC hR S q hq).full
      ((input G S.value).metricBudget P (by norm_num)
        (metricBudget P (by norm_num)
            (G.smul S.value).toFieldTower (residual G S.value).toFieldTower)
        (q+1)) = growth P := by
  change energyConstant P
    (growthBudgetBase 1 0 0+growthBudgetSlope 1 0*sobolevEmbeddingConstant P 6*1)
    (growthBudgetSlope 1 0*sobolevEmbeddingConstant P 6*metricAmplification 1)
    (1/1) 1 pressureBound 1 1 0 0 1 = growth P
  norm_num [growthBudgetBase,growthBudgetSlope,growth]

/-- The all-order drift-aware budget of a divergence-free small datum on `[0, 1]`. -/
@[expose] def budget (hdiv : ∀ t, G.path t ∈ divergenceFreeSpace P 1 (0 : ℝ^3)) :
    Euler.AllOrderDriftCorrection.Budget P (by norm_num : (0 : ℝ) < 1) (input G S.value) where
  metric :=
      metricBudget P (by norm_num) (G.smul S.value).toFieldTower (residual G S.value).toFieldTower
  radius := S.radius P
  growthCoefficient := growth P
  delta := S.value
  initialRadius := initialRadius R
  spatial := driftBudget G hG hC hR S
  growth_bound q hq := by exact (driftBudget_growth G hG hC hR S q hq).le
  delta_pos := S.positive
  delta_le_one := S.one
  radius_pos := initialRadius_pos R hR
  decay _ _ := by
    change 2*growth P*(4*S.value*C+S.value)*1 ≤ initialRadius R/2
    simpa only [mul_one] using S.shrink
  scale _ _ := by
    change initialRadius R*0 ≤ 1
    simp only [mul_zero,zero_le_one]
  small _ _ := by
    change 2*(S.value^2*residualCost P C R)*Real.exp (3*growth P*1) ≤ S.value/2
    simpa only [mul_one] using S.residual
  radius_eq _ _ _ := rfl
  divergence t := (divergenceFreeSpace P 1 (0 : ℝ^3)).smul_mem S.value (hdiv t)

end Euler.SmallCorrection
