/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudget
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeRowErrors

/-!
# Node-independent bounds of the row error budget of the residual kernel of a family

For a family with its stored weighted columns (`ℛ : ResidualStages 𝒟`), as in
`NavierStokes.Nonuniqueness.Determinant.ResidualRowBudget`: at the nodes `j ≤ 1806`, with the real
first-stage values of the field `a`, the node constants and their errors, the `ℓ¹` error of its
field series `p` is at most `resSL1Nat ℛ a p / 2^132` (`seriesErrL1_le_nat`) and its `ℓ¹` size at
most `resXANat ℛ a p / 2^122` (`sum_abs_seriesEx_le_nat`), natural numbers computed from the checked
magnitudes `stageAbsNum ℛ`, `stageErrNum ℛ` and the family magnitudes and dyadic node-constant
bounds of the route. The bounds of the profile combinations are those of the route.
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualRows ResidualKernel

variable {𝒟 : TableFamily} (ℛ : ResidualStages 𝒟)


/-! ### Natural numbers of the bounds -/

/-- The numerator over `2^132` of the bound of `seriesErrL1` of the field series `p` of the
field `a`. -/
def resSL1Nat (a p : ℕ) : ℕ :=
  ((fieldProgB p).map fun g ↦ natSum 150 (fieldL1Term (stageAbsNum ℛ a) (stageErrNum ℛ a) g)).sum

/-- The numerator over `2^122` of the bound of the `ℓ¹` size of the field series `p`. -/
def resXANat (a p : ℕ) : ℕ :=
  ((fieldProgB p).map fun g ↦ natSum 150 (fieldXTerm (stageAbsNum ℛ a) g)).sum

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The `ℓ¹` errors of the field series.** -/
theorem seriesErrL1_le_nat {a : ℕ} (ha : a < 25) {p : ℕ} (hp : p < 16) :
    seriesErrL1 (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun v l ↦ (stageErrNum ℛ a v l : ℝ) / 2 ^ 12)
            (fun n ↦ resNodeConst n (resBeta j)) ncErr p ≤
      (resSL1Nat ℛ a p : ℝ) / 2 ^ 132 := by
  refine (seriesErrL1_le_B (HB := fun v l ↦ (stageAbsNum ℛ a v l : ℝ) / 2 ^ 49)
    (DB := fun v l ↦ (stageErrNum ℛ a v l : ℝ) / 2 ^ 12)
    (fieldProgramR_dom (resNodeConst_le_resKN hj) (fun n _ ↦ ncErr_le_resEN n) hp)
    fun g hg l hl t ht ↦ ⟨abs_resStage_le_num ℛ ha (fieldProgB_vec hp g hg t ht) hl _,
      by positivity, le_rfl⟩).trans (le_of_eq ?_)
  rw [resSL1Nat]
  exact list_sum_map_div_cast _ _ _ _ fun g ↦ groupL1B_field _ _ g

/-- **The `ℓ¹` sizes of the field series.** -/
theorem sum_abs_seriesEx_le_nat {a : ℕ} (ha : a < 25) {p : ℕ} (hp : p < 16) :
    ∑ u ∈ range (fLen p), |seriesEx (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) p u| ≤ (resXANat ℛ a p : ℝ) / 2 ^ 122 := by
  refine (sum_abs_seriesEx_le_B (ε := ncErr) (HB := fun v l ↦ (stageAbsNum ℛ a v l : ℝ) / 2 ^ 49)
    (fun n hn ↦ abs_nodeConst_sub_le hj hn) hp
    (fieldProgramR_dom (resNodeConst_le_resKN hj) (fun n _ ↦ ncErr_le_resEN n) hp)
    fun g hg l hl t ht ↦ abs_resStage_le_num ℛ ha (fieldProgB_vec hp g hg t ht) hl _).trans
    (le_of_eq ?_)
  rw [resXANat]
  exact list_sum_map_div_cast _ _ _ _ fun g ↦ groupXB_field _ g

end Node

end NavierStokes.Nonuniqueness.Shifted
