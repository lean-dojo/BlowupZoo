/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetStored

/-!
# The row error budget of the residual rows of a family

`ResidualRowBudgets 𝒟` adds to the stored budgets of a family the bounds of its residual rows over
`2^80`, rounded up (slot `3 a + k` of `128` bits) and of its pressure rows (slot `2 a + k`),
checked against the numerators `resErrRowNat` and `resErrYNat`. At every node `j ≤ 1806` and for
every field `a < 25`, the `ℓ¹` bound `rowL1` of the residual row `k < 3` is at most
`resErrRow ℛ a k / 2^80` (`rowL1_node_le`), and the reduced pressure rows `k < 2` are within
`resErrY ℛ a k / 2^80` (`errY_node_le`).
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualRows ResidualKernel

/-- The stored budgets of a family with the bounds of its residual rows and of its pressure
rows over `2^80`, rounded up, checked against `resErrRowNat` and `resErrYNat`. -/
structure ResidualRowBudgets (𝒟 : TableFamily) extends ResidualBudgets 𝒟 where
  /-- The bounds of the residual rows, slot `3 a + k` of `128` bits. -/
  errRowLit : ℕ
  /-- The bounds of the pressure rows, slot `2 a + k` of `128` bits. -/
  errYLit : ℕ
  /-- The check of the bounds of the residual rows. -/
  errRowLit_check : ∀ t : Fin 75, Nat.ble (resErrRowNat toResidualBudgets (t / 3) (t % 3))
    (slot 128 t errRowLit * 2 ^ 472) = true
  /-- The check of the bounds of the pressure rows. -/
  errYLit_check : ∀ t : Fin 50, Nat.ble (resErrYNat toResidualBudgets (t / 2) (t % 2))
    (slot 128 t errYLit * 2 ^ 152) = true

variable {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟)

/-- The row bound of the component `k < 3` of the field `a` over `2^80`. -/
def resErrRow (a k : ℕ) : ℕ := slot 128 (3 * a + k) ℛ.errRowLit

/-- The pressure row bound of the component `k < 2` of the field `a` over `2^80`. -/
def resErrY (a k : ℕ) : ℕ := slot 128 (2 * a + k) ℛ.errYLit

/-- **The row bounds of the stored numbers.** -/
theorem rowL1_stored_le : ∀ a < 25, ∀ k < 3,
    rowL1 k (fun p ↦ (resSL1 ℛ.toResidualBudgets a p : ℝ) / 2 ^ 132)
        (fun p ↦ (resXA ℛ.toResidualBudgets a p : ℝ) / 2 ^ 122)
      (fun g ↦ (resCL1 g : ℝ) / 2 ^ 260) (fun g ↦ (resCA g : ℝ) / 2 ^ 205) ≤
      (resErrRow ℛ a k : ℝ) / 2 ^ 80 := by
  intro a ha k hk
  have h := Nat.le_of_ble_eq_true (ℛ.errRowLit_check ⟨3 * a + k, by omega⟩)
  simp only [show (3 * a + k) / 3 = a by omega, show (3 * a + k) % 3 = k by omega] at h
  rw [rowL1_nat, resErrRow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (resErrRowNat ℛ.toResidualBudgets a k : ℝ) ≤
      (slot 128 (3 * a + k) ℛ.errRowLit : ℝ) * 2 ^ 472 := by
    exact_mod_cast h
  calc (rowL1Nat k (resSL1 ℛ.toResidualBudgets a) (resXA ℛ.toResidualBudgets a) resCL1 resCA : ℝ) *
      2 ^ 80 =
        (resErrRowNat ℛ.toResidualBudgets a k : ℝ) * 2 ^ 80 := rfl
    _ ≤ (slot 128 (3 * a + k) ℛ.errRowLit : ℝ) * 2 ^ 472 * 2 ^ 80 := by gcongr
    _ = _ := by ring

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The row bounds at the nodes.** -/
theorem rowL1_node_le {a : ℕ} (ha : a < 25) {k : ℕ} (hk : k < 3) :
    rowL1 k (seriesErrL1 (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun v l ↦ (stageErrNum ℛ.toResidualStages a v l : ℝ) / 2 ^ 12)
            (fun n ↦ resNodeConst n (resBeta j)) ncErr)
      (fun p ↦ ∑ u ∈ range (fLen p), |seriesEx (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta
          j))
        (fun n ↦ resNodeConst n (resBeta j)) p u|)
      (comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (fun n ↦ resNodeConst n (resBeta j)) ncErr)
      (fun g ↦ ∑ t ∈ range (gLen g), |comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) g t|) ≤ (resErrRow ℛ a k : ℝ) / 2 ^ 80 :=
  (rowL1_mono (fun p hp ↦ seriesErrL1_le_resSL1 ℛ.toResidualBudgets hj ha hp)
    (fun p hp ↦ sum_abs_seriesEx_le_resXA ℛ.toResidualBudgets hj ha hp)
        (fun g hg ↦ comboErrL1_le_resCL1 hj hg)
    (fun g hg ↦ sum_abs_comboEx_le_resCA hj hg) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by positivity) (fun g hg ↦ comboErrL1_nonneg_node hj hg)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)).trans (rowL1_stored_le ℛ a ha k hk)

/-- **The pressure row bounds at the nodes**: the bound `150 + seriesErrL1 / 2^52` of
`sum_abs_nodeY_sub_le` (scale `2^48`) over `2^48`. -/
theorem errY_node_le {a : ℕ} (ha : a < 25) {k : ℕ} (hk : k < 2) :
    (150 + seriesErrL1 (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun v l ↦ (stageErrNum ℛ.toResidualStages a v l : ℝ) / 2 ^ 12)
            (fun n ↦ resNodeConst n (resBeta j)) ncErr
        (14 + k) / 2 ^ 52) / 2 ^ 48 ≤ (resErrY ℛ a k : ℝ) / 2 ^ 80 := by
  have h := Nat.le_of_ble_eq_true (ℛ.errYLit_check ⟨2 * a + k, by omega⟩)
  simp only [show (2 * a + k) / 2 = a by omega, show (2 * a + k) % 2 = k by omega] at h
  unfold resErrYNat at h
  have h' : (150 * 2 ^ 184 + resSL1 ℛ.toResidualBudgets a (14 + k) : ℝ) ≤
      (slot 128 (2 * a + k) ℛ.errYLit : ℝ) * 2 ^ 152 := by
    exact_mod_cast h
  have hs := seriesErrL1_le_resSL1 ℛ.toResidualBudgets hj ha (p := 14 + k) (by omega)
  rw [resErrY, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (150 + seriesErrL1 (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun v l ↦ (stageErrNum ℛ.toResidualStages a v l : ℝ) / 2 ^ 12)
            (fun n ↦ resNodeConst n (resBeta j)) ncErr
        (14 + k) / 2 ^ 52) * 2 ^ 80 ≤
        (150 + (resSL1 ℛ.toResidualBudgets a (14 + k) : ℝ) / 2 ^ 132 / 2 ^ 52) * 2 ^ 80 := by gcongr
    _ = (150 * 2 ^ 184 + (resSL1 ℛ.toResidualBudgets a (14 + k) : ℝ)) * 2 ^ 48 / 2 ^ 152 := by ring
    _ ≤ (slot 128 (2 * a + k) ℛ.errYLit : ℝ) * 2 ^ 152 * 2 ^ 48 / 2 ^ 152 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity)
    _ = _ := by ring

end Node

end NavierStokes.Nonuniqueness.Shifted
