/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstBounds

/-!
# Bounds of the real node constants of the residual kernel

The real node constants `resNodeConst n β` are at most `resNodeConstMax n` in absolute value: `1`
for the sine and the cosine, `1/44` for the products `sin β cos β / 22`, `1/4`, `1/2 + 1/242` and
`1/968` for the coefficients `coefU`, `coefD1`, `coefD2`, `1/22` for the others, at every `β`
(`abs_resNodeConst_le_of_ne`). The quotient `coefN 22 β = -cos β / (22² sin β)` (constant `7`)
vanishes at `β = 0` and is at most `1806 / (484 j)` at the node `β_j`, `1 ≤ j ≤ 1806`
(`abs_coefN_resBeta_le`), so at most `1806 / 484` on all the nodes `j ≤ 1806`
(`abs_resNodeConst_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The bounds of the real node constants. -/
def resNodeConstMax (n : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 44
  | 3 => 1 / 22
  | 4 => 1 / 4
  | 5 => 1 / 2 + 1 / 242
  | 6 => 1 / 968
  | 7 => 1806 / 484
  | 8 => 1 / 44
  | 9 => 1 / 44
  | _ => 1 / 22

/-- The sine-cosine product has magnitude at most one half at every angle, by the double-angle sine
identity; this sharpens bounds for the transport coefficients. -/
theorem abs_sin_mul_cos_le_half (β : ℝ) : |Real.sin β * Real.cos β| ≤ 1 / 2 := by
  have h := Real.abs_sin_le_one (2 * β)
  rw [Real.sin_two_mul, show 2 * Real.sin β * Real.cos β = 2 * (Real.sin β * Real.cos β) by ring,
    abs_mul, abs_two] at h
  linarith

/-- On the nodes `j ≤ 1806`, `sin β_j ≥ j / 1806`. -/
theorem natCast_div_le_sin_resBeta {j : ℕ} (hj : j ≤ 1806) :
    (j : ℝ) / 1806 ≤ Real.sin (resBeta j) := by
  have hj'' : (j : ℝ) ≤ 1806 := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (x := resBeta j) (by unfold resBeta; positivity) (by
    unfold resBeta
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith)
  have e : 2 / Real.pi * resBeta j = j / 1806 := by
    unfold resBeta; field_simp
  rwa [e] at h

/-- **The quotient constant at the nodes.** -/
theorem abs_coefN_resBeta_le {j : ℕ} (hj0 : 1 ≤ j) (hj : j ≤ 1806) :
    |coefN 22 (resBeta j)| ≤ 1806 / (484 * j) := by
  have hs := natCast_div_le_sin_resBeta hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hspos : 0 < Real.sin (resBeta j) := lt_of_lt_of_le (by positivity) hs
  unfold coefN
  rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 22 ^ 2 * Real.sin (resBeta j)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := Real.abs_cos_le_one (resBeta j)
  have h1 : (j : ℝ) ≤ Real.sin (resBeta j) * 1806 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 1806)).mp hs
  calc |Real.cos (resBeta j)| * (484 * j) ≤ 1 * (484 * j) := by gcongr
    _ ≤ 1806 * (22 ^ 2 * Real.sin (resBeta j)) := by nlinarith

/-- **The node constants other than `7`**, at every `β`. -/
theorem abs_resNodeConst_le_of_ne {n : ℕ} (hn : n ≠ 7) (β : ℝ) :
    |resNodeConst n β| ≤ resNodeConstMax n := by
  have hs := Real.abs_sin_le_one β
  have hc := Real.abs_cos_le_one β
  have hsc := abs_sin_mul_cos_le_half β
  have hs2 : Real.sin β ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
  have hc2 : Real.cos β ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  have hs20 := sq_nonneg (Real.sin β)
  have hc20 := sq_nonneg (Real.cos β)
  match n, hn with
  | 0, _ => exact hs
  | 1, _ => exact hc
  | 2, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    linarith
  | 3, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    linarith
  | 4, _ =>
    simp only [resNodeConst, resNodeConstMax, coefU]
    rw [show -(1 / 2) * (Real.sin β * Real.cos β) + 3 * Real.sin β * Real.cos β ^ 3 / 22 ^ 2 =
      (Real.sin β * Real.cos β) * (-(1 / 2) + 3 * Real.cos β ^ 2 / 484) by ring, abs_mul]
    have h1 : |-(1 / 2) + 3 * Real.cos β ^ 2 / 484| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 / 2 * (1 / 2) := mul_le_mul hsc h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  | 5, _ =>
    simp only [resNodeConst, resNodeConstMax, coefD1]
    have h1 : |2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hs20 hc20]
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]
  | 6, _ =>
    simp only [resNodeConst, resNodeConstMax, coefD2]
    rw [show -(Real.sin β * Real.cos β ^ 3) / 22 ^ 2 =
      -((Real.sin β * Real.cos β) * Real.cos β ^ 2) / 484 by ring, abs_div, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 484), abs_of_nonneg hc20]
    have := mul_le_mul hsc hc2 hc20 (by norm_num)
    linarith
  | 8, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    have := mul_le_mul hsc hc (abs_nonneg _) (by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  | 9, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    have := mul_le_mul hsc hs (abs_nonneg _) (by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  | 10, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    linarith
  | 11, _ =>
    simp only [resNodeConst, resNodeConstMax]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 22), abs_of_nonneg hs20]
    linarith
  | n + 12, _ =>
    simp only [resNodeConst, resNodeConstMax]
    norm_num

/-- **The node constants.** For `n < 13` and every node `j ≤ 1806`. -/
theorem abs_resNodeConst_le : ∀ n < 13, ∀ j ≤ 1806,
    |resNodeConst n (resBeta j)| ≤ resNodeConstMax n := by
  intro n _ j hj
  by_cases h7 : n = 7
  · subst h7
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num [resNodeConst, resNodeConstMax, resBeta, coefN]
    · have h := abs_coefN_resBeta_le hj0 hj
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      calc _ ≤ (1806 : ℝ) / (484 * j) := h
        _ ≤ (1806 : ℝ) / (484 * 1) := by gcongr
        _ = resNodeConstMax 7 := by simp [resNodeConstMax]
  · exact abs_resNodeConst_le_of_ne h7 _

end NavierStokes.Nonuniqueness.Determinant
