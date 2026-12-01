/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.MidpointChecks
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Panels
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Sums

/-! # Certified bounds for the two logarithmic moment integrals

All regular panel integrals are bounded by checked integer numerators.
Their exact sum and the analytic endpoint tail bounds fit the two rational
targets required by the mixed time derivative estimate.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open MeasureTheory Set _root_.DeGregorio.LinearStability.VelocityMoments

/-- The checked midpoint bounds control the entire regular part of either moment. -/
private theorem integral_momentDensity_regular_le (endpoint : Bool) :
    (∫ x in (0 : ℝ)..(7999 / 800), momentDensity endpoint x) ≤
      (numeratorPrefix endpoint 63 : ℝ) / (307200000000 * 3141592 ^ 2) := by
  have hint (k : ℕ) (hk : k < 7999) :
      IntervalIntegrable (momentDensity endpoint) volume
        ((k : ℝ) / 800) (((k + 1 : ℕ) : ℝ) / 800) := by
    have hkr : (k : ℝ) < 7999 := by exact_mod_cast hk
    apply intervalIntegrable_momentDensity endpoint (by positivity)
    · push_cast
      linarith
    · push_cast
      linarith only [hkr]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hle :
      (∑ k ∈ Finset.range 7999,
        ∫ x in ((k : ℝ) / 800)..(((k + 1 : ℕ) : ℝ) / 800), momentDensity endpoint x) ≤
      ∑ k ∈ Finset.range 7999,
        (momentNumerator endpoint k : ℝ) / (307200000000 * 3141592 ^ 2) := by
    apply Finset.sum_le_sum
    intro k hk
    let i : Fin 7999 := ⟨k, Finset.mem_range.mp hk⟩
    have hK : MidpointCheck i (kernelRow i.val) := by
      simpa only [MidpointRowCheck, dite_eq_left i.isLt] using all_midpoint_row_checks i
    simpa only [Nat.cast_add, Nat.cast_one] using integral_momentDensity_panel_le endpoint i hK
  rw [hsum] at hle
  have he :
      (∑ k ∈ Finset.range 7999,
        (momentNumerator endpoint k : ℝ) / (307200000000 * 3141592 ^ 2)) =
      (numeratorPrefix endpoint 63 : ℝ) / (307200000000 * 3141592 ^ 2) := by
    rw [← Finset.sum_div, ← Int.cast_sum, sum_momentNumerator]
  simpa only [Nat.cast_zero, zero_div, Nat.cast_ofNat, he] using hle

/-- The full moment is bounded by the exact regular sum and its analytic tail budget. -/
private theorem integral_momentDensity_le (endpoint : Bool) :
    (∫ x in Ioo 0 10, momentDensity endpoint x) ≤
      (numeratorPrefix endpoint 63 : ℝ) / (307200000000 * 3141592 ^ 2) +
        (if endpoint then 3 / 200 else 1 / 20000000) := by
  have hreg := intervalIntegrable_momentDensity endpoint
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 7999 / 800)
    (by norm_num : (7999 / 800 : ℝ) ≤ 10)
  have htail := intervalIntegrable_momentDensity endpoint
    (by norm_num : (0 : ℝ) ≤ 7999 / 800) (by norm_num : (7999 / 800 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) ≤ 10)
  have ht :
      (∫ x in (7999 / 800 : ℝ)..10, momentDensity endpoint x) ≤
        (if endpoint then 3 / 200 else 1 / 20000000) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (7999 / 800 : ℝ) ≤ 10),
      integral_Ioc_eq_integral_Ioo]
    cases endpoint
    · exact integral_origin_density_tail_le_rational
    · exact integral_endpoint_density_tail_le_rational
  have h := add_le_add (integral_momentDensity_regular_le endpoint) ht
  rw [intervalIntegral.integral_add_adjacent_intervals hreg htail] at h
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo] using h

/-- The exact sums and tails certify any supplied pair of valid moment targets. -/
private theorem moment_integral_boundsWith (parameters : MomentParameters)
    (hbudget : MomentBudgetCheck parameters) : MomentIntegralBoundsWith parameters := by
  constructor
  · refine (integral_momentDensity_le false).trans ?_
    simp only [Bool.false_eq_true, ite_false]
    have h := (Rat.cast_le (K := ℝ)).mpr hbudget.1
    push_cast at h
    exact h
  · refine (integral_momentDensity_le true).trans ?_
    simp only [ite_true]
    have h := (Rat.cast_le (K := ℝ)).mpr hbudget.2
    push_cast at h
    exact h


/-- Both moment targets hold for the canonical parameter choice. -/
theorem moment_integral_bounds : MomentIntegralBounds :=
  moment_integral_boundsWith canonicalMomentParameters rational_moment_budgets

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
