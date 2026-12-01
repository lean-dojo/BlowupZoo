/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvRowBudgetRows

/-!
# The row error budget of the even residual rows

At every node `j ≤ 1806` and for every even field `a < 19`, the `ℓ¹` bound `evRowL1` of the
residual row `k < 3`, with the real first-stage values, node constants and their errors, is at
most `evErrRow a k / 2^80` (`evRowL1_node_le`), and the bound `(301/2 + evSeriesErrL1 / 2^68) /
2^48` of the reduced pressure row `k < 2` at most `evErrY a k / 2^80` (`evErrY_node_le`).
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant ResidualRows

/-- The row bound of the component `k < 3` of the field `a` over `2^80`. -/
def evErrRow (a k : ℕ) : ℕ := slot 128 (3 * a + k) evErrRowLit

/-- The pressure row bound of the component `k < 2` of the field `a` over `2^80`. -/
def evErrY (a k : ℕ) : ℕ := slot 128 (2 * a + k) evErrYLit

/-- **The row bounds of the stored numbers.** -/
theorem evRowL1_stored_le : ∀ a < 19, ∀ k < 3,
    evRowL1 k (fun p ↦ (evSL1 a p : ℝ) / 2 ^ 115) (fun p ↦ (evXA a p : ℝ) / 2 ^ 106)
      (fun g ↦ (resCL1 g : ℝ) / 2 ^ 260) (fun g ↦ (resCA g : ℝ) / 2 ^ 205) ≤
      (evErrRow a k : ℝ) / 2 ^ 80 := by
  intro a ha k hk
  have h := Nat.le_of_ble_eq_true (evErrRowLit_check ⟨3 * a + k, by omega⟩)
  simp only [show (3 * a + k) / 3 = a by omega, show (3 * a + k) % 3 = k by omega] at h
  rw [evRowL1_nat, evErrRow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (evErrRowNat a k : ℝ) ≤ (slot 128 (3 * a + k) evErrRowLit : ℝ) * 2 ^ 471 := by
    exact_mod_cast h
  calc (evRowL1Nat k (evSL1 a) (evXA a) resCL1 resCA : ℝ) * 2 ^ 80 =
        (evErrRowNat a k : ℝ) * 2 ^ 80 := rfl
    _ ≤ (slot 128 (3 * a + k) evErrRowLit : ℝ) * 2 ^ 471 * 2 ^ 80 := by gcongr
    _ = _ := by ring

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The row bounds at the nodes.** -/
theorem evRowL1_node_le {a : ℕ} (ha : a < 19) {k : ℕ} (hk : k < 3) :
    evRowL1 k (evSeriesErrL1 (evH a j) (evδ a) (evκ j) evNcErr) (evSeriesAbs (evH a j) (evκ j))
      (comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (evκ j) evNcErr)
      (fun g ↦ ∑ t ∈ range (gLen g), |comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (evκ j) g t|) ≤ (evErrRow a k : ℝ) / 2 ^ 80 :=
  (evRowL1_mono (fun p hp ↦ evSeriesErrL1_le_evSL1 hj ha hp)
    (fun p hp ↦ evSeriesAbs_le_evXA hj ha hp) (fun g hg ↦ evComboErrL1_le hj hg)
    (fun g hg ↦ evComboAbs_le hj hg) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by positivity) (fun g hg ↦ evComboErrL1_nonneg hj hg)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)).trans (evRowL1_stored_le a ha k hk)

/-- **The pressure row bounds at the nodes.** -/
theorem evErrY_node_le {a : ℕ} (ha : a < 19) {k : ℕ} (hk : k < 2) :
    (301 / 2 + evSeriesErrL1 (evH a j) (evδ a) (evκ j) evNcErr (14 + k) / 2 ^ 68) / 2 ^ 48 ≤
      (evErrY a k : ℝ) / 2 ^ 80 := by
  have h := Nat.le_of_ble_eq_true (evErrYLit_check ⟨2 * a + k, by omega⟩)
  simp only [show (2 * a + k) / 2 = a by omega, show (2 * a + k) % 2 = k by omega] at h
  unfold evErrYNat at h
  have h' : (301 * 2 ^ 182 + evSL1 a (14 + k) : ℝ) ≤
      (slot 128 (2 * a + k) evErrYLit : ℝ) * 2 ^ 151 := by
    exact_mod_cast h
  have hs := evSeriesErrL1_le_evSL1 hj ha (p := 14 + k) (by omega)
  rw [evErrY, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (301 / 2 + evSeriesErrL1 (evH a j) (evδ a) (evκ j) evNcErr (14 + k) / 2 ^ 68) * 2 ^ 80 ≤
        (301 / 2 + (evSL1 a (14 + k) : ℝ) / 2 ^ 115 / 2 ^ 68) * 2 ^ 80 := by gcongr
    _ = (301 * 2 ^ 182 + (evSL1 a (14 + k) : ℝ)) * 2 ^ 48 / 2 ^ 151 := by ring
    _ ≤ (slot 128 (2 * a + k) evErrYLit : ℝ) * 2 ^ 151 * 2 ^ 48 / 2 ^ 151 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity)
    _ = _ := by ring

end Node

end NavierStokes.Nonuniqueness.EvenResidual
