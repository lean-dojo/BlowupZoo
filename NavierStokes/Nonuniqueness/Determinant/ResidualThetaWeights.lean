/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ThetaWeightLower

/-!
# The `θ` weights of the kernel pairings

The kernel pairs rows with the moments `m̃_k = -momentNat k / 2^40`, each within `2^-41` of
`1 / (1 - 4k²)` (`abs_residualMoment_sub_le`), so its `θ` weights `w̃_n` are within
`thetaEta ≈ 9.1e-7` relative of the sine weights `quarterSinWeight 612 n`
(`abs_resThetaWeight_sub_le`); they are nonnegative and sum to `1` (`sum_resThetaWeight`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset
open CAS.Analysis

/-- The relative distance of the kernel `θ` weights from the sine weights. -/
def thetaEta : ℝ := 2 * 1000000 * (613 / 2 ^ 41) / 612

/-- The residual moments approximate the exact sine-weight moments within `2^-41`: moment zero is
exact, while the others are rounded at scale `2^40`. -/
theorem abs_residualMoment_sub_le (k : ℕ) :
    |residualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)| ≤ 1 / 2 ^ 41 := by
  unfold residualMoment
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · rw [ite_eq_right hk.ne']
    have hD : 1 ≤ 4 * k ^ 2 - 1 := by
      have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
      omega
    set D := 4 * k ^ 2 - 1 with hDdef
    have hDr : ((D : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 - 1 := by
      rw [hDdef, Nat.cast_sub (by have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk; omega)]
      push_cast; ring
    have hm : momentNat k = (2 * 2 ^ 40 + D) / (2 * D) := rfl
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    -- `momentNat k` is the nearest integer to `2^40 / D`
    have h1 : (momentNat k : ℝ) * (2 * D) ≤ 2 * 2 ^ 40 + D := by
      have := Nat.div_mul_le_self (2 * 2 ^ 40 + D) (2 * D)
      rw [← hm] at this
      exact_mod_cast this
    have h2 : (2 * 2 ^ 40 + D : ℝ) < ((momentNat k : ℝ) + 1) * (2 * D) := by
      have := Nat.lt_succ_iff.mpr (le_refl ((2 * 2 ^ 40 + D) / (2 * D)))
      have h := Nat.lt_mul_div_succ (2 * 2 ^ 40 + D) (show 0 < 2 * D by omega)
      rw [← hm] at h
      have : 2 * 2 ^ 40 + D < 2 * D * (momentNat k + 1) := h
      have : ((2 * 2 ^ 40 + D : ℕ) : ℝ) < ((2 * D * (momentNat k + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this
      linarith
    have e : 1 / (1 - 4 * (k : ℝ) ^ 2) = -(1 / D) := by
      rw [hDr, show (1 : ℝ) - 4 * (k : ℝ) ^ 2 = -(4 * (k : ℝ) ^ 2 - 1) by ring, div_neg]
    rw [e, abs_le]
    constructor
    · rw [show -(1 / (2 : ℝ) ^ 41) ≤ -((momentNat k : ℝ) / 2 ^ 40) - -(1 / D) ↔
          (momentNat k : ℝ) * (2 * D) ≤ 2 * 2 ^ 40 + D by
        constructor <;> intro h
        · have : (momentNat k : ℝ) / 2 ^ 40 ≤ 1 / D + 1 / 2 ^ 41 := by linarith
          rw [div_le_iff₀ (by positivity)] at this
          have h' : (1 / (D : ℝ) + 1 / 2 ^ 41) * 2 ^ 40 * (2 * D) = 2 * 2 ^ 40 + D := by
            field_simp
          nlinarith
        · have : (momentNat k : ℝ) ≤ (2 * 2 ^ 40 + D) / (2 * D) := by
            rw [le_div_iff₀ (by positivity)]; exact h
          have h' : (2 * 2 ^ 40 + (D : ℝ)) / (2 * D) = 2 ^ 40 * (1 / D + 1 / 2 ^ 41) := by
            field_simp
          rw [h'] at this
          have : (momentNat k : ℝ) / 2 ^ 40 ≤ 1 / D + 1 / 2 ^ 41 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith]
      exact h1
    · have : (2 * 2 ^ 40 + (D : ℝ)) / (2 * D) < (momentNat k : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; exact h2
      have h' : (2 * 2 ^ 40 + (D : ℝ)) / (2 * D) = 2 ^ 40 * (1 / D + 1 / 2 ^ 41) := by
        field_simp
      rw [h'] at this
      have h3 : 2 ^ 40 * (1 / (D : ℝ) - 1 / 2 ^ 41) < momentNat k := by
        have e2 : 2 ^ 40 * (1 / (D : ℝ) - 1 / 2 ^ 41) = 2 ^ 40 * (1 / D + 1 / 2 ^ 41) - 1 := by
          ring
        linarith
      have : 1 / (D : ℝ) - 1 / 2 ^ 41 < (momentNat k : ℝ) / 2 ^ 40 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith

/-- **The kernel `θ` weights are within `thetaEta` relative of the sine weights.** -/
theorem abs_resThetaWeight_sub_le (n : Fin 613) :
    |resThetaWeight n - quarterSinWeight 612 n| ≤ thetaEta * quarterSinWeight 612 n := by
  have hE : ∑ k ∈ range (612 + 1), trapezoidFactor 612 k *
      |residualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)| ≤ 613 / 2 ^ 41 := by
    calc ∑ k ∈ range (612 + 1), trapezoidFactor 612 k *
          |residualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)|
        ≤ ∑ _k ∈ range (612 + 1), (1 : ℝ) * (1 / 2 ^ 41) := by
          refine sum_le_sum fun k _ ↦ mul_le_mul ?_ (abs_residualMoment_sub_le k)
            (abs_nonneg _) (by norm_num)
          unfold trapezoidFactor; split_ifs <;> norm_num
      _ = 613 / 2 ^ 41 := by rw [sum_const, card_range]; norm_num
  have h := abs_cosineRuleWeight_sub_le_mul residualMoment hE n
  unfold resThetaWeight thetaEta
  exact h

/-- The accumulated relative angular-weight allowance on the 613-node rule is below one, so
comparison with the exact sine weights yields nonnegativity. -/
theorem thetaEta_lt_one : thetaEta < 1 := by unfold thetaEta; norm_num

/-- Every residual-kernel angular weight on the 613-node grid is nonnegative, using its relative
error bound and the certified lower bound for the exact sine weights. -/
theorem resThetaWeight_nonneg (n : Fin 613) : 0 ≤ resThetaWeight n := by
  have h := abs_le.mp (abs_resThetaWeight_sub_le n)
  have hq : 0 ≤ quarterSinWeight 612 n := le_trans (by
    unfold trapezoidFactor; split_ifs <;> norm_num) (trapezoidFactor_mul_le_quarterSinWeight n)
  have : thetaEta * quarterSinWeight 612 n ≤ quarterSinWeight 612 n := by
    nlinarith [thetaEta_lt_one]
  linarith [h.1]

/-- The kernel `θ` weights sum to `1`: the rule reproduces the moment `m̃_0 = 1`. -/
theorem sum_resThetaWeight : ∑ n : Fin 613, resThetaWeight n = 1 := by
  have h := sum_cosineRuleWeight_mul_cos_two_mul (P := 612) (k := 0) (by norm_num) (by norm_num)
    residualMoment
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  unfold resThetaWeight
  rw [h]
  unfold residualMoment
  simp

end NavierStokes.Nonuniqueness.Determinant
