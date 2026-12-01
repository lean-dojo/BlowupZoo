/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvRowBudgetField0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvRowBudgetField1
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvRowBudgetField2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvRowBudgetField3
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudgetStored

/-!
# The stored budget numbers of the even residual rows

The checked numerators of the two series quantities, read from the literals of
`Certificates/EvRowBudgetField0` to `Field3`: `evSL1 a p / 2^115` bounds the `ℓ¹` error
`evSeriesErrL1` of the even field series `p` of the field `a` and `evXA a p / 2^106` its `ℓ¹`
size, at every node `j ≤ 1806` (`evSeriesErrL1_le_evSL1`, `evSeriesAbs_le_evXA`). The profile
combinations read the node constants `2, 3, 8, 9` only, where the even and the odd constants
agree (`comboErrL1_evκ`, `comboEx_evκ`), so their stored bounds are those of the odd kernel. The
numerators of the row bounds over `2^551` and of the pressure row bounds over `2^231` are
`evErrRowNat a k` and `evErrYNat a k`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant ResidualRows

/-- The stored numerator over `2^115` of the bound of `evSeriesErrL1` of the series `p` of the
field `a`. -/
def evSL1 (a p : ℕ) : ℕ :=
  cond (Nat.blt a 5) (slot 256 (16 * a + p) evSL1Lit0) <|
  cond (Nat.blt a 10) (slot 256 (16 * (a - 5) + p) evSL1Lit1) <|
  cond (Nat.blt a 15) (slot 256 (16 * (a - 10) + p) evSL1Lit2)
    (slot 256 (16 * (a - 15) + p) evSL1Lit3)

/-- The stored numerator over `2^106` of the bound of `evSeriesAbs` of the series `p` of the
field `a`. -/
def evXA (a p : ℕ) : ℕ :=
  cond (Nat.blt a 5) (slot 256 (16 * a + p) evXALit0) <|
  cond (Nat.blt a 10) (slot 256 (16 * (a - 5) + p) evXALit1) <|
  cond (Nat.blt a 15) (slot 256 (16 * (a - 10) + p) evXALit2)
    (slot 256 (16 * (a - 15) + p) evXALit3)

/-- For the nineteen stored fields and sixteen series, the selected literal slots equal the computed
natural error and size numerators, including the shorter final field block. -/
theorem evSL1_evXA_eq {a p : ℕ} (ha : a < 19) (hp : p < 16) :
    evSL1 a p = evSL1Nat a p ∧ evXA a p = evXANat a p := by
  have key : ∀ {L1 L2 : ℕ} {k a0 : ℕ}, natAll 16 (fun p ↦
      Nat.beq (slot 256 (16 * k + p) L1) (evSL1Nat (a0 + k) p) &&
        Nat.beq (slot 256 (16 * k + p) L2) (evXANat (a0 + k) p)) = true → a0 + k = a →
      slot 256 (16 * k + p) L1 = evSL1Nat a p ∧ slot 256 (16 * k + p) L2 = evXANat a p := by
    intro L1 L2 k a0 hc he
    have h := natAll_spec hc hp
    rw [Bool.and_eq_true] at h
    rw [← he]
    exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
  unfold evSL1 evXA
  by_cases h5 : a < 5
  · simp only [show Nat.blt a 5 = true from Nat.blt_eq.mpr h5, Bool.cond_true]
    exact key (evFieldBudgetLit0_check ⟨a, h5⟩) (show 0 + a = a by omega)
  have hb5 : Nat.blt a 5 = false := Bool.eq_false_iff.mpr fun h' ↦ h5 (Nat.blt_eq.mp h')
  by_cases h10 : a < 10
  · simp only [hb5, show Nat.blt a 10 = true from Nat.blt_eq.mpr h10, Bool.cond_true,
      Bool.cond_false]
    exact key (evFieldBudgetLit1_check ⟨a - 5, by omega⟩) (show 5 + (a - 5) = a by omega)
  have hb10 : Nat.blt a 10 = false := Bool.eq_false_iff.mpr fun h' ↦ h10 (Nat.blt_eq.mp h')
  by_cases h15 : a < 15
  · simp only [hb5, hb10, show Nat.blt a 15 = true from Nat.blt_eq.mpr h15, Bool.cond_true,
      Bool.cond_false]
    exact key (evFieldBudgetLit2_check ⟨a - 10, by omega⟩) (show 10 + (a - 10) = a by omega)
  have hb15 : Nat.blt a 15 = false := Bool.eq_false_iff.mpr fun h' ↦ h15 (Nat.blt_eq.mp h')
  simp only [hb5, hb10, hb15, Bool.cond_false]
  exact key (evFieldBudgetLit3_check ⟨a - 15, by omega⟩) (show 15 + (a - 15) = a by omega)

/-! ### The profile combinations read four node constants -/

section Congr

variable {HA δA : ℕ → ℕ → ℝ} {κ κ' ε ε' : ℕ → ℝ} (h2 : κ 2 = κ' 2) (h3 : κ 3 = κ' 3)
  (h8 : κ 8 = κ' 8) (h9 : κ 9 = κ' 9)
include h2 h3 h8 h9

/-- The exact profile program depends on node constants only at indices 2, 3, 8 and 9; agreement
there preserves every profile series program. -/
theorem profProgramEx_congr (p : ℕ) : profProgramEx κ p = profProgramEx κ' p := by
  unfold profProgramEx
  rw [h2, h3, h8, h9]

/-- Agreement of node constants 2, 3, 8 and 9 preserves every exact profile-combination coefficient,
including its shifted layout. -/
theorem comboEx_congr (g t : ℕ) : comboEx HA κ g t = comboEx HA κ' g t := by
  simp only [comboEx, pShiftEx, profSeriesEx, profProgramEx_congr h2 h3 h8 h9]

/-- Agreement of the four used node constants and their error bounds preserves the ℓ¹ error budget
of every profile combination. -/
theorem comboErrL1_congr (e2 : ε 2 = ε' 2) (e3 : ε 3 = ε' 3) (e8 : ε 8 = ε' 8) (e9 : ε 9 = ε' 9)
    (g : ℕ) : comboErrL1 HA δA κ ε g = comboErrL1 HA δA κ' ε' g := by
  have hErr : ∀ p, profProgramErr ε p = profProgramErr ε' p := fun p ↦ by
    unfold profProgramErr
    rw [e2, e3, e8, e9]
  have hR : ∀ p, profProgramR κ ε p = profProgramR κ' ε' p := fun p ↦ by
    unfold profProgramR
    rw [profProgramEx_congr h2 h3 h8 h9, hErr]
  simp only [comboErrL1, profSeriesErrL1, hR]

end Congr

/-- Except at the extra even constant 13, the exact even node constants coincide with the odd
residual constants at their common node angle. -/
theorem evκ_eq {j n : ℕ} (hn : n ≠ 13) : evκ j n = resNodeConst n (resBeta j) := by
  simp only [evκ, evNodeConstReal, hn, ↓reduceIte, evBeta_eq_resBeta]

/-- Except for constant 13, the even node-constant error allowance is the odd residual allowance. -/
theorem evNcErr_eq {n : ℕ} (hn : n ≠ 13) : evNcErr n = ncErr n := by
  simp only [evNcErr, hn, ↓reduceIte]

/-- The exact profile combinations are unchanged by using the even node constants, since their
programs never read the extra constant 13. -/
theorem comboEx_evκ (HA : ℕ → ℕ → ℝ) (j g t : ℕ) :
    comboEx HA (evκ j) g t = comboEx HA (fun n ↦ resNodeConst n (resBeta j)) g t :=
  comboEx_congr (evκ_eq (by norm_num)) (evκ_eq (by norm_num)) (evκ_eq (by norm_num))
    (evκ_eq (by norm_num)) g t

/-- The profile-combination ℓ¹ error budget is identical for the even and odd node constants and
allowances, so the same stored profile bounds apply. -/
theorem comboErrL1_evκ (HA δA : ℕ → ℕ → ℝ) (j g : ℕ) :
    comboErrL1 HA δA (evκ j) evNcErr g =
      comboErrL1 HA δA (fun n ↦ resNodeConst n (resBeta j)) ncErr g :=
  comboErrL1_congr (evκ_eq (by norm_num)) (evκ_eq (by norm_num)) (evκ_eq (by norm_num))
    (evκ_eq (by norm_num)) (evNcErr_eq (by norm_num)) (evNcErr_eq (by norm_num))
    (evNcErr_eq (by norm_num)) (evNcErr_eq (by norm_num)) g

/-! ### The bounds at the nodes -/

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The `ℓ¹` errors of the even field series**, stored. -/
theorem evSeriesErrL1_le_evSL1 {a : ℕ} (ha : a < 19) {p : ℕ} (hp : p < 16) :
    evSeriesErrL1 (evH a j) (evδ a) (evκ j) evNcErr p ≤ (evSL1 a p : ℝ) / 2 ^ 115 := by
  rw [(evSL1_evXA_eq ha hp).1]
  exact evSeriesErrL1_le_nat hj ha hp

/-- **The `ℓ¹` sizes of the even field series**, stored. -/
theorem evSeriesAbs_le_evXA {a : ℕ} (ha : a < 19) {p : ℕ} (hp : p < 16) :
    evSeriesAbs (evH a j) (evκ j) p ≤ (evXA a p : ℝ) / 2 ^ 106 := by
  rw [(evSL1_evXA_eq ha hp).2]
  exact evSeriesAbs_le_nat hj ha hp

/-- **The `ℓ¹` errors of the profile combinations** with the even node constants. -/
theorem evComboErrL1_le {g : ℕ} (hg : g < 14) :
    comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (evκ j) evNcErr g ≤ (resCL1 g : ℝ) / 2 ^ 260 := by
  rw [comboErrL1_evκ]
  exact comboErrL1_le_resCL1 hj hg

/-- **The `ℓ¹` sizes of the profile combinations** with the even node constants. -/
theorem evComboAbs_le {g : ℕ} (hg : g < 14) :
    ∑ t ∈ range (gLen g), |comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (evκ j) g t| ≤ (resCA g : ℝ) / 2 ^ 205 := by
  simp only [comboEx_evκ]
  exact sum_abs_comboEx_le_resCA hj hg

/-- At certified nodes `j ≤ 1806`, the fourteen even-kernel profile-combination error budgets are
nonnegative, by their agreement with the odd budgets. -/
theorem evComboErrL1_nonneg {g : ℕ} (hg : g < 14) :
    0 ≤ comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
      (fun v l ↦ (profStageNum v l : ℝ)) (evκ j) evNcErr g := by
  rw [comboErrL1_evκ]
  exact comboErrL1_nonneg_node hj hg

end Node

/-- The numerator over `2^551` of the row bound of the component `k < 3` of the field `a`. -/
def evErrRowNat (a k : ℕ) : ℕ := evRowL1Nat k (evSL1 a) (evXA a) resCL1 resCA

/-- The numerator over `2^231` of the pressure row bound `(301/2 + SL1 / 2^68) / 2^48` of the
component `k < 2` of the field `a`. -/
def evErrYNat (a k : ℕ) : ℕ := 301 * 2 ^ 182 + evSL1 a (14 + k)

end NavierStokes.Nonuniqueness.EvenResidual
