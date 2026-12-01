/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.NodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ThetaWeightLower

/-!
# The `θ` weights of the even kernel pairings

The even kernel pairs rows with the moments `m̃_k = -evMomentNat k / 2^56`, each within `2^-57` of
`1 / (1 - 4k²)` (`abs_evResidualMoment_sub_le`), so its `θ` weights `w̃_n` are within
`evThetaEta ≈ 1.4e-11` relative of the sine weights `quarterSinWeight 612 n`
(`abs_evThetaWeight_sub_le`); they are nonnegative and sum to `1` (`sum_evThetaWeight`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant
open CAS.Analysis

/-- The relative distance of the even kernel `θ` weights from the sine weights. -/
def evThetaEta : ℝ := 2 * 1000000 * (613 / 2 ^ 57) / 612

/-- The even residual moments approximate the exact sine-weight moments `1/(1-4*k²)` within `2^-57`;
the zeroth moment is exact and the others are rounded at scale `2^56`. -/
theorem abs_evResidualMoment_sub_le (k : ℕ) :
    |evResidualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)| ≤ 1 / 2 ^ 57 := by
  unfold evResidualMoment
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
    have hm : evMomentNat k = (2 * 2 ^ 56 + D) / (2 * D) := rfl
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    -- `evMomentNat k` is the nearest integer to `2^40 / D`
    have h1 : (evMomentNat k : ℝ) * (2 * D) ≤ 2 * 2 ^ 56 + D := by
      have := Nat.div_mul_le_self (2 * 2 ^ 56 + D) (2 * D)
      rw [← hm] at this
      exact_mod_cast this
    have h2 : (2 * 2 ^ 56 + D : ℝ) < ((evMomentNat k : ℝ) + 1) * (2 * D) := by
      have := Nat.lt_succ_iff.mpr (le_refl ((2 * 2 ^ 56 + D) / (2 * D)))
      have h := Nat.lt_mul_div_succ (2 * 2 ^ 56 + D) (show 0 < 2 * D by omega)
      rw [← hm] at h
      have : 2 * 2 ^ 56 + D < 2 * D * (evMomentNat k + 1) := h
      have : ((2 * 2 ^ 56 + D : ℕ) : ℝ) < ((2 * D * (evMomentNat k + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this
      linarith
    have e : 1 / (1 - 4 * (k : ℝ) ^ 2) = -(1 / D) := by
      rw [hDr, show (1 : ℝ) - 4 * (k : ℝ) ^ 2 = -(4 * (k : ℝ) ^ 2 - 1) by ring, div_neg]
    rw [e, abs_le]
    constructor
    · rw [show -(1 / (2 : ℝ) ^ 57) ≤ -((evMomentNat k : ℝ) / 2 ^ 56) - -(1 / D) ↔
          (evMomentNat k : ℝ) * (2 * D) ≤ 2 * 2 ^ 56 + D by
        constructor <;> intro h
        · have : (evMomentNat k : ℝ) / 2 ^ 56 ≤ 1 / D + 1 / 2 ^ 57 := by linarith
          rw [div_le_iff₀ (by positivity)] at this
          have h' : (1 / (D : ℝ) + 1 / 2 ^ 57) * 2 ^ 56 * (2 * D) = 2 * 2 ^ 56 + D := by
            field_simp
          nlinarith
        · have : (evMomentNat k : ℝ) ≤ (2 * 2 ^ 56 + D) / (2 * D) := by
            rw [le_div_iff₀ (by positivity)]; exact h
          have h' : (2 * 2 ^ 56 + (D : ℝ)) / (2 * D) = 2 ^ 56 * (1 / D + 1 / 2 ^ 57) := by
            field_simp
          rw [h'] at this
          have : (evMomentNat k : ℝ) / 2 ^ 56 ≤ 1 / D + 1 / 2 ^ 57 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith]
      exact h1
    · have : (2 * 2 ^ 56 + (D : ℝ)) / (2 * D) < (evMomentNat k : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; exact h2
      have h' : (2 * 2 ^ 56 + (D : ℝ)) / (2 * D) = 2 ^ 56 * (1 / D + 1 / 2 ^ 57) := by
        field_simp
      rw [h'] at this
      have h3 : 2 ^ 56 * (1 / (D : ℝ) - 1 / 2 ^ 57) < evMomentNat k := by
        have e2 : 2 ^ 56 * (1 / (D : ℝ) - 1 / 2 ^ 57) = 2 ^ 56 * (1 / D + 1 / 2 ^ 57) - 1 := by
          ring
        linarith
      have : 1 / (D : ℝ) - 1 / 2 ^ 57 < (evMomentNat k : ℝ) / 2 ^ 56 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith

/-- **The even kernel `θ` weights are within `evThetaEta` relative of the sine weights.** -/
theorem abs_evThetaWeight_sub_le (n : Fin 613) :
    |evThetaWeight n - quarterSinWeight 612 n| ≤ evThetaEta * quarterSinWeight 612 n := by
  have hE : ∑ k ∈ range (612 + 1), trapezoidFactor 612 k *
      |evResidualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)| ≤ 613 / 2 ^ 57 := by
    calc ∑ k ∈ range (612 + 1), trapezoidFactor 612 k *
          |evResidualMoment k - 1 / (1 - 4 * (k : ℝ) ^ 2)|
        ≤ ∑ _k ∈ range (612 + 1), (1 : ℝ) * (1 / 2 ^ 57) := by
          refine sum_le_sum fun k _ ↦ mul_le_mul ?_ (abs_evResidualMoment_sub_le k)
            (abs_nonneg _) (by norm_num)
          unfold trapezoidFactor; split_ifs <;> norm_num
      _ = 613 / 2 ^ 57 := by rw [sum_const, card_range]; norm_num
  have h := abs_cosineRuleWeight_sub_le_mul evResidualMoment hE n
  unfold evThetaWeight evThetaEta
  exact h

/-- The accumulated relative error allowance for the 613-node angular rule is less than one, so its
comparison with the sine weights implies positivity. -/
theorem evThetaEta_lt_one : evThetaEta < 1 := by unfold evThetaEta; norm_num

/-- Every even-kernel angular weight on the 613-node grid is nonnegative, using the relative
perturbation bound and the positive lower bound for the exact sine weights. -/
theorem evThetaWeight_nonneg (n : Fin 613) : 0 ≤ evThetaWeight n := by
  have h := abs_le.mp (abs_evThetaWeight_sub_le n)
  have hq : 0 ≤ quarterSinWeight 612 n := le_trans (by
    unfold trapezoidFactor; split_ifs <;> norm_num) (trapezoidFactor_mul_le_quarterSinWeight n)
  have : evThetaEta * quarterSinWeight 612 n ≤ quarterSinWeight 612 n := by
    nlinarith [evThetaEta_lt_one]
  linarith [h.1]

/-- The even kernel `θ` weights sum to `1`: the rule reproduces the moment `m̃_0 = 1`. -/
theorem sum_evThetaWeight : ∑ n : Fin 613, evThetaWeight n = 1 := by
  have h := sum_cosineRuleWeight_mul_cos_two_mul (P := 612) (k := 0) (by norm_num) (by norm_num)
    evResidualMoment
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  unfold evThetaWeight
  rw [h]
  unfold evResidualMoment
  simp

end NavierStokes.Nonuniqueness.EvenResidual
