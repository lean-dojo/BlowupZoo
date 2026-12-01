/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableGram
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRule
public import NavierStokes.Nonuniqueness.Correction.ResidualGramEven

/-!
# The residual Gram field of the frozen even fields

The ball energies `∫_{B(0,32)} ‖Q ψ̄_j - P_j‖²` of the compensated even fields against the
intermediate fields are at most `evenTabT2 j` (`evenTab_ball_le`): the rule value of the even
table kernel (`evenTab_value_mem`), its node errors (`evenTab_errSum_le`) and the remainder of the
rule (`abs_integral_ball_evenTable_sub_le`). Their sum is below `10 ^ (-6)`
(`sum_evenTabT2_le`), which closes the residual Gram field (`evenTab_residual_gram`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset MeasureTheory Metric NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.EvenResidual

/-- The bound of the ball energy of `Q ψ̄_j - P_j`. -/
def evenTabT2 (j : Fin 19) : ℝ :=
  (evenTabCenterNum j : ℝ) / 2 ^ 60 + 1 / 10 ^ 10 + 3 / 10 ^ 9 + 2 * π * (2 / 10 ^ 11)

/-- **The ball energies.** -/
theorem evenTab_ball_le (j : Fin 19) :
    ∫ x in ball (0 : ℝ^3) 32, ‖evenCompensatedEigenfunction j x - intermediateField j x‖ ^ 2 ≤
      evenTabT2 j := by
  have h := abs_integral_ball_evenTable_sub_le j (evenTabY j) (evenTabE j) (evenTab_hy j)
  have hV := evenTab_value_mem j
  have hE := evenTab_errSum_le j
  unfold evenTabT2
  have h1 := (abs_le.mp h).2
  have h2 := (abs_le.mp hV).2
  nlinarith [h1, h2, hE]

/-- The sum of the 19 signed even residual-energy center numerators is at most `2^39` on the `2^-60`
grid; the check bounds their signed sum rather than the sum of their absolute values. -/
theorem evenTabCenterNum_sum_le : ∑ j : Fin 19, evenTabCenterNum j ≤ 2 ^ 39 := by
  unfold evenTabCenterNum
  decide +kernel

/-- The sum of all 19 even residual-energy upper bounds is at most `10^-6`, including the center,
node-error and radial-remainder allowances for each field. -/
theorem sum_evenTabT2_le : ∑ j, evenTabT2 j ≤ 1 / 10 ^ 6 := by
  have hs := evenTabCenterNum_sum_le
  have hs' : (∑ j : Fin 19, (evenTabCenterNum j : ℝ)) ≤ 2 ^ 39 := by exact_mod_cast hs
  have hπ : π < 3.15 := pi_lt_d2
  unfold evenTabT2
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (∑ j : Fin 19, (evenTabCenterNum j : ℝ)) / 2 ^ 60 ≤ 2 ^ 39 / 2 ^ 60 :=
    div_le_div_of_nonneg_right hs' (by positivity)
  have h2 : ((19 : ℕ) : ℝ) * (2 * π * (2 / 10 ^ 11)) ≤ 19 * (2 * 3.15 * (2 / 10 ^ 11)) := by
    push_cast
    nlinarith
  have h3 : (2 : ℝ) ^ 39 / 2 ^ 60 + ((19 : ℕ) : ℝ) * (1 / 10 ^ 10) + ((19 : ℕ) : ℝ) * (3 / 10 ^ 9) +
      19 * (2 * 3.15 * (2 / 10 ^ 11)) ≤ 1 / 10 ^ 6 := by norm_num
  linarith

/-- **The residual Gram field of the frozen even fields.** -/
theorem evenTab_residual_gram (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • evenFieldResidual frozenEvenFields j x‖ ^ 2 ≤
      (residualGramBound : ℝ) * ∑ j, c j ^ 2 :=
  NavierStokes.Nonuniqueness.even_residual_gram_of_ball evenTab_ball_le sum_evenTabT2_le c

end NavierStokes.Nonuniqueness.Ball
