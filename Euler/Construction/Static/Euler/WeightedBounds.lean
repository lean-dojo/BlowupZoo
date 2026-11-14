/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Correction
public import Euler.Correction.AllOrder.Drift.Pressure.Bounds

/-!
# Weighted bounds of the local solution

The weighted Sobolev norms of order six of the exact lifted velocity and of its time derivative are
bounded at the fixed radius `retainedRadius R` by `ε` times explicit constants. The constants
`baseErrorFactor` and `staticTimeCost` depend only on `P` and `R`, and `mixedAmplitude` only on `P`,
`C`, `R`, so the bounds are uniform over all data with the same jet bound.

## Main definitions

* `retainedRadius`: the weighted radius `ρ₀(16R)/4` kept by the correction, where `ρ₀` is the
  initial radius of the small-data correction
* `baseErrorFactor`: the correction error factor `metricAmplification 1 / 2`
* `staticSourceCost`: the source bound of the correction for the identity metric at the retained
  radius
* `staticTimeCost`: the time-derivative cost `(1 + 2·pressureBound·449)·staticSourceCost`

## Main results

* `retainedRadius_small`: `retainedRadius R · mixedRadius R ≤ 1/2`
* `budget_retainedRadius`: the reduced radius of the correction budget is the retained radius
* `budget_staticTimeCost`: the time-derivative cost of the correction budget is `staticTimeCost`
* `correction_weighted`: the weighted norm of the correction is at most `ε · baseErrorFactor`
* `exact_weighted`: the weighted norm of the exact velocity is at most
  `ε (2·mixedAmplitude + baseErrorFactor)`
* `time_weighted`: the weighted norm of the exact time derivative is at most `ε · staticTimeCost`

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

open Set EulerSmoothLimit EulerLpTranslation Euler.AllOrderDriftCorrection
  Euler.AllOrderCorrectionData Euler.SobolevGevreyOperators Euler.GevreyCorrectionSourceBounds
  Euler.GevreyMetricEstimate Euler.ConstantCorrection

/-- The weighted radius `ρ₀(16R)/4` kept by the correction, where `ρ₀` is the initial radius of
the small-data correction. -/
def retainedRadius (R : ℝ) : ℝ := Euler.SmallCorrection.initialRadius (mixedRadius R)/4

/-- The correction error factor `metricAmplification 1 / 2`. -/
def baseErrorFactor : ℝ := metricAmplification 1/2

/-- The retained radius is positive. -/
theorem retainedRadius_pos (R : ℝ) (hR : 0 ≤ R) : 0 < retainedRadius R :=
  div_pos (Euler.SmallCorrection.initialRadius_pos _ (mixedRadius_nonneg R hR)) (by norm_num)

/-- `retainedRadius R · mixedRadius R ≤ 1/2`. -/
private theorem retainedRadius_small (R : ℝ) (hR : 0 ≤ R) :
    retainedRadius R*mixedRadius R ≤ 1/2 := by
  have h := Euler.SmallCorrection.initialRadius_mul _ (mixedRadius_nonneg R hR)
  dsimp [retainedRadius]
  nlinarith

/-- The error factor is nonnegative. -/
theorem baseErrorFactor_nonneg : 0 ≤ baseErrorFactor :=
  div_nonneg (zero_le_one.trans (metricAmplification_one_le (by norm_num : (0 : ℝ) < 1)))
      (by norm_num)

variable (P : ℝ) [Fact (0 < P)]

/-- The source bound of the correction for the identity metric at the retained radius. -/
def staticSourceCost (R : ℝ) : ℝ :=
  sourceBound P 1 1 0 0 1 baseErrorFactor
    ((8/Euler.SmallCorrection.initialRadius (mixedRadius R))*baseErrorFactor)

/-- The time-derivative cost `(1 + 2·pressureBound·449)·staticSourceCost`. -/
def staticTimeCost (R : ℝ) : ℝ := (1+2*pressureBound*(448*1+1))*staticSourceCost P R

/-- The source cost is nonnegative. -/
private theorem staticSourceCost_nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ staticSourceCost P R :=
  sourceBound_nonneg P zero_le_one zero_le_one le_rfl le_rfl zero_le_one baseErrorFactor_nonneg
    (mul_nonneg (div_nonneg (by norm_num)
      (Euler.SmallCorrection.initialRadius_pos _ (mixedRadius_nonneg R hR)).le)
          baseErrorFactor_nonneg)

/-- The time-derivative cost is nonnegative. -/
theorem staticTimeCost_nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ staticTimeCost P R := by
  have hS := staticSourceCost_nonneg P R hR
  have hP := zero_le_one.trans pressureBound_one_le
  unfold staticTimeCost
  positivity

variable (u : SmoothL2Field ℝ^3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
  (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The reduced radius of the correction budget is the retained radius. -/
private theorem budget_retainedRadius :
    (correctionBudget P u C R hC hR hu hdiv).reducedRadius P=retainedRadius R := rfl

/-- The time-derivative cost of the correction budget is `staticTimeCost`. -/
private theorem budget_staticTimeCost (q : ℕ) (hq : 6 ≤ q) :
    (correctionBudget P u C R hC hR hu hdiv).timeDerivativeCost P q hq=staticTimeCost P R := rfl

/-- The weighted norm of the correction is at most `ε · baseErrorFactor`. -/
private theorem correction_weighted (n : ℕ) (t : Icc (0 : ℝ) 1) :
    weightedNorm P 6 n (retainedRadius R)
      (((correctionBudget P u C R hC hR hu hdiv).fieldTower P).realization (n+6) t) ≤
      amplitude P C R hC hR*baseErrorFactor := by
  have h := (correctionBudget P u C R hC hR hu hdiv).fieldTower_reducedNorm P (n+6) n le_rfl t
  change _ ≤ metricAmplification 1*(amplitude P C R hC hR/2) at h
  exact h.trans_eq (by unfold baseErrorFactor; ring)

/-- The weighted norm of the exact velocity is at most `ε (2·mixedAmplitude + baseErrorFactor)`. -/
theorem exact_weighted (n : ℕ) (t : Icc (0 : ℝ) 1) :
    weightedNorm P 6 n (retainedRadius R)
      ((exactPacket P u C R hC hR hu hdiv).velocity.realization (n+6) t) ≤
      amplitude P C R hC hR*(2*mixedAmplitude P C R+baseErrorFactor) := by
  have hw := Euler.SmallCorrection.scaled_word (Euler.StaticCylinder.field P 1 u)
    (Euler.StaticCylinder.field_wordBound P 1 u 6 C R hC hR hu)
    (amplitude P C R hC hR) (amplitude_pos P C R hC hR).le
  have hb := hw.toFieldTower_weightedNorm_le_two (mixedRadius_nonneg R hR)
    (mul_nonneg (amplitude_pos P C R hC hR).le (mixedAmplitude_nonneg P C R hC hR))
    (n+6) n le_rfl (retainedRadius R) (retainedRadius_pos R hR) (retainedRadius_small R hR) t
  change weightedNorm P 6 n (retainedRadius R)
    (((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR)).toFieldTower.realization
      (n+6) t+
      ((correctionBudget P u C R hC hR hu hdiv).fieldTower P).realization (n+6) t) ≤ _
  apply (weightedNorm_add_le P 6 n le_rfl (retainedRadius R) (retainedRadius_pos R hR) _ _).trans
  exact (add_le_add hb (correction_weighted P u C R hC hR hu hdiv n t)).trans_eq
      (by unfold mixedAmplitude; ring)

/-- The weighted norm of the exact time derivative is at most `ε · staticTimeCost`. -/
theorem time_weighted (n : ℕ) (t : Icc (0 : ℝ) 1) :
    weightedNorm P 6 n (retainedRadius R)
      (((correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower P).realization (n+6) t) ≤
      amplitude P C R hC hR*staticTimeCost P R := by
  have h := (correctionBudget P u C R hC hR hu hdiv).timeDerivativeTower_reducedNorm_delta
    P (n+6) (by omega) n (by omega) (n+6) le_rfl t
  rw [budget_retainedRadius,budget_staticTimeCost] at h
  exact h.trans_eq (mul_comm _ _)

end Euler.Static
