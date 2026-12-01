/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ThetaWeightLowerPart0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ThetaWeightLowerPart1
public import PDE.Analysis.SpecialFunctions.Trigonometric.CosineRuleGram

/-!
# The sine weights in `θ` of the residual rule are bounded below

Every weight of the quarter sine rule with `612` intervals is at least `10^-6` times its
trapezoid factor (`trapezoidFactor_mul_le_quarterSinWeight`), from the checked lower bounds of the
two ranges. The weights of the cosine rule with any moments `μ'` that differ from the exact moments
`1 / (1 - 4k²)` by `e_k` with `∑_{k ≤ 612} h_k |e_k| ≤ E` differ from the sine weights by at most
`(2/612) h_n E`, hence by at most `η w_n` with `η = 2 · 10^6 E / 612`
(`abs_cosineRuleWeight_sub_le_mul`): the rounding of the moment kernel is a relative change of the
nonnegative weights.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics PDE.Analysis NavierStokes.SpectralProfile Finset
open CAS.Analysis

/-- Each quarter-sine quadrature weight on the 612-interval angular grid is at least `10^-6` times
its trapezoid factor, including both endpoint half-weights, by the two checked node ranges. -/
theorem trapezoidFactor_mul_le_quarterSinWeight (n : Fin 613) :
    (1 / 1000000 : ℝ) * trapezoidFactor 612 n ≤ quarterSinWeight 612 n := by
  have hr := rangeAll_append thetaWeightLower_range0 thetaWeightLower_range1
  have h := forall_of_rangeAll hr n
  have hpos : 0 < sinWeightLower 612 100 thetaCosWord n := by
    have : 0 < trapezoidDouble 612 n := by
      unfold trapezoidDouble
      cases (Nat.beq (n : ℕ) 0 || Nat.beq (n : ℕ) 612) <;> decide
    exact lt_of_lt_of_le (by positivity) h
  have hl := le_quarterSinWeight_of_sinWeightLower 612 100 (by norm_num) (by norm_num)
    thetaCosWord n (by
      have h := abs_quarterSinWeight_sub_pairedWordEntry_le (N := 612) (p := 62) (by norm_num)
        trigTableWords612_eq n
      convert h using 4
      · funext m
        rw [pairedWordEntry_trigTableWords612, signedSlot, slotBias_succ, thetaCosWord]
        push_cast
        norm_num) hpos
  have hc : ((500000000000000000000000000 * trapezoidDouble 612 n : ℕ) : ℝ) ≤
      (sinWeightLower 612 100 thetaCosWord n : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, trapezoidDouble_eq] at hc
  have hh : 0 ≤ trapezoidFactor 612 n := by unfold trapezoidFactor; split_ifs <;> norm_num
  have hnum : (1 / 1000000 : ℝ) ≤ (500000000000000000000000000 : ℕ) * 2 / (612 * 2 ^ 100) := by
    norm_num
  refine le_trans ?_ hl
  calc (1 / 1000000 : ℝ) * trapezoidFactor 612 n
      ≤ (500000000000000000000000000 : ℕ) * 2 / (612 * 2 ^ 100) * trapezoidFactor 612 n :=
        mul_le_mul_of_nonneg_right hnum hh
    _ = ((500000000000000000000000000 : ℕ) * (2 * trapezoidFactor 612 n)) / (612 * 2 ^ 100) := by
        ring
    _ ≤ _ := div_le_div_of_nonneg_right hc (by positivity)

/-- **Rounded moments change the weights relatively.** If the moments `μ'` differ from
`1 / (1 - 4k²)` by `e_k` with `∑_{k ≤ 612} h_k |e_k| ≤ E`, the weights of the cosine rule of `μ'`
are within `η w_n` of the sine weights, `η = 2 · 10^6 E / 612`. -/
theorem abs_cosineRuleWeight_sub_le_mul (μ' : ℕ → ℝ) {E : ℝ}
    (hE : ∑ k ∈ range (612 + 1), trapezoidFactor 612 k *
      |μ' k - 1 / (1 - 4 * (k : ℝ) ^ 2)| ≤ E)
    (n : Fin 613) :
    |cosineRuleWeight 612 μ' n - quarterSinWeight 612 n| ≤
      2 * 1000000 * E / 612 * quarterSinWeight 612 n := by
  have hh : 0 ≤ trapezoidFactor 612 n := by unfold trapezoidFactor; split_ifs <;> norm_num
  rw [quarterSinWeight_eq_cosineRuleWeight, cosineRuleWeight_sub]
  refine (abs_cosineRuleWeight_le _ _).trans ?_
  have hl := trapezoidFactor_mul_le_quarterSinWeight n
  rw [quarterSinWeight_eq_cosineRuleWeight] at hl
  simp only [Pi.sub_apply]
  have h612 : ((612 : ℕ) : ℝ) = 612 := by norm_num
  rw [h612]
  calc 2 / 612 * trapezoidFactor 612 n * ∑ x ∈ range (612 + 1), trapezoidFactor 612 x *
        |μ' x - 1 / (1 - 4 * (x : ℝ) ^ 2)|
      ≤ 2 / 612 * trapezoidFactor 612 n * E := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 2 * 1000000 * E / 612 * ((1 / 1000000 : ℝ) * trapezoidFactor 612 n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by
        have hE0 : 0 ≤ E := le_trans (sum_nonneg fun k _ ↦ mul_nonneg (by
          unfold trapezoidFactor; split_ifs <;> norm_num) (abs_nonneg _)) hE
        positivity)

end NavierStokes.Nonuniqueness.Determinant
