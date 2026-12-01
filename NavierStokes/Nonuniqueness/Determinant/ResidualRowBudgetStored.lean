/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualRowBudgetCombo

/-!
# The stored budget numbers of the profile combinations

The checked numerators of the budget quantities of the profile, read from the literals of
`Certificates/ResidualRowBudgetCombo`: `resCL1 g / 2^260` and `resCA g / 2^205` bound the `ℓ¹`
error and size of the profile combination `g` at every node `j ≤ 1806` (`resCL1_resCA_eq`,
`comboErrL1_le_resCL1`, `sum_abs_comboEx_le_resCA`). The budgets of the field series of a family of
fields and the numerators of its row bounds are `Shifted.resSL1`, `Shifted.resXA`,
`Shifted.resErrRowNat` and `Shifted.resErrYNat`.
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows ResidualKernel

/-- The stored numerator over `2^260` of the bound of `comboErrL1` of the combination `g`. -/
def resCL1 (g : ℕ) : ℕ := slot 512 g resCL1Lit

/-- The stored numerator over `2^205` of the bound of the `ℓ¹` size of the combination `g`. -/
def resCA (g : ℕ) : ℕ := slot 512 g resCALit

/-- The stored budgets of the combinations are their numerators `resCL1Nat` and
`resCANat`. -/
theorem resCL1_resCA_eq {g : ℕ} (hg : g < 14) : resCL1 g = resCL1Nat g ∧ resCA g = resCANat g := by
  have hc := resComboBudgetLit_check ⟨g, hg⟩
  rw [Bool.and_eq_true] at hc
  exact ⟨Nat.eq_of_beq_eq_true hc.1, Nat.eq_of_beq_eq_true hc.2⟩

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The `ℓ¹` errors of the profile combinations**, stored. -/
theorem comboErrL1_le_resCL1 {g : ℕ} (hg : g < 14) :
    comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (fun n ↦ resNodeConst n (resBeta j)) ncErr g ≤
      (resCL1 g : ℝ) / 2 ^ 260 := by
  rw [(resCL1_resCA_eq hg).1]
  exact comboErrL1_le_nat hj hg

/-- **The `ℓ¹` sizes of the profile combinations**, stored. -/
theorem sum_abs_comboEx_le_resCA {g : ℕ} (hg : g < 14) :
    ∑ t ∈ range (gLen g), |comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) g t| ≤ (resCA g : ℝ) / 2 ^ 205 := by
  rw [(resCL1_resCA_eq hg).2]
  exact sum_abs_comboEx_le_nat hj hg

/-- The `ℓ¹` error bound of a profile combination at a node is nonnegative. -/
theorem comboErrL1_nonneg_node {g : ℕ} (hg : g < 14) :
    0 ≤ comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
      (fun v l ↦ (profStageNum v l : ℝ)) (fun n ↦ resNodeConst n (resBeta j)) ncErr g := by
  unfold comboErrL1
  refine add_nonneg (by positivity) (div_nonneg (List.sum_nonneg fun y hy ↦ ?_) (by positivity))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hp := (comboTerms_shape g hg x hx).1
  refine mul_nonneg (abs_nonneg _) ?_
  unfold profSeriesErrL1
  refine sum_nonneg fun l _ ↦ add_nonneg (mul_nonneg ?_ ?_) (by positivity)
  · exact scalErr_nonneg (fun r hr ↦ (profProgramR_terms (fun n hn ↦ abs_nodeConst_sub_le hj hn)
      hp r hr).2) fun _ _ ↦ by positivity
  · have : 0 ≤ famL1 (11 + (profProgramR (fun n ↦ resNodeConst n (resBeta j)) ncErr x.2.1).2) l :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity

end Node

end NavierStokes.Nonuniqueness.Determinant
