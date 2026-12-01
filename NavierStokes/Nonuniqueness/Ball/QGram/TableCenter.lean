/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramAssembly

/-!
# The centre of the table kernel sums on the grid `2 ^ (-60)`

`tabCenter R P / 2 ^ 60` is within `2 ^ (-58)` of `(R + (π / 2) P / 2 ^ 8) / (4 π 2 ^ 168)`, the
value of the weighted pair sums `R`, `P` of the table kernel (its `π / 2` parts are on the grid
`2 ^ (-112)`, eight bits below the rational parts) (`abs_tabValue_sub_center_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real

/-- The centre of `(R + (π / 2) P / 2 ^ 8) / (4 π 2 ^ 168)` on the grid `2 ^ (-60)`. -/
def tabCenter (R P : ℤ) : ℤ := (R * gramPiK + P * 2 ^ 189 + 2 ^ 307) / 2 ^ 308

set_option exponentiation.threshold 512 in
/-- **The centre.** For `|R| ≤ 2 ^ 180`, `tabCenter R P / 2 ^ 60` is within `2 ^ (-58)` of
`(R + (π / 2) P / 2 ^ 8) / (4 π 2 ^ 168)`. -/
theorem abs_tabValue_sub_center_le {R P : ℤ} (hR : |R| ≤ 2 ^ 180) :
    |((R : ℝ) + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168) - (tabCenter R P : ℝ) / 2 ^ 60| ≤
      1 / 2 ^ 58 := by
  have hπ := pi_pos
  set X : ℤ := R * gramPiK + P * 2 ^ 189 with hX
  set C := tabCenter R P with hC
  have hdiv := Int.mul_ediv_add_emod (X + 2 ^ 307) (2 ^ 308)
  have hmod0 := Int.emod_nonneg (X + 2 ^ 307) (by norm_num : (2 : ℤ) ^ 308 ≠ 0)
  have hmod1 := Int.emod_lt_of_pos (X + 2 ^ 307) (by norm_num : (0 : ℤ) < 2 ^ 308)
  have hCdef : C = (X + 2 ^ 307) / 2 ^ 308 := rfl
  rw [← hCdef] at hdiv
  have hCX : |(C : ℝ) * 2 ^ 308 - X| ≤ 2 ^ 307 := by
    have h1 : (2 : ℤ) ^ 308 * C + (X + 2 ^ 307) % 2 ^ 308 = X + 2 ^ 307 := hdiv
    have h2 : |C * 2 ^ 308 - X| ≤ 2 ^ 307 := by
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast h2
  have hRR : |(R : ℝ)| ≤ 2 ^ 180 := by exact_mod_cast hR
  have hK1 := gramPiK_le
  have hK2 := le_gramPiK_add
  have hdK : |2 ^ 200 / (4 * π) - (gramPiK : ℝ)| ≤ 2 ^ 129 := by
    rw [abs_le]; constructor <;> linarith
  have key : ((R : ℝ) + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168) - (C : ℝ) / 2 ^ 60 =
      ((R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK) + (X - (C : ℝ) * 2 ^ 308)) / 2 ^ 368 := by
    have hπ0 : π ≠ 0 := hπ.ne'
    rw [hX]
    push_cast
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 368), div_le_div_iff₀
    (by positivity) (by positivity)]
  have hprod : |(R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK)| ≤ 2 ^ 180 * 2 ^ 129 := by
    rw [abs_mul]; exact mul_le_mul hRR hdK (abs_nonneg _) (by positivity)
  have hsum := abs_add_le ((R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK)) (X - (C : ℝ) * 2 ^ 308)
  rw [abs_sub_comm] at hCX
  have h3 := hsum.trans (add_le_add hprod hCX)
  calc _ ≤ ((2 : ℝ) ^ 180 * 2 ^ 129 + 2 ^ 307) * 2 ^ 58 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 1 * 2 ^ 368 := by norm_num

end NavierStokes.Nonuniqueness.Ball
