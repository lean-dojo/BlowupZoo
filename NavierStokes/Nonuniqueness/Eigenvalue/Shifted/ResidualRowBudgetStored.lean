/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudgetStored
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudget

/-!
# The stored budget numbers of the residual rows of a family

`ResidualBudgets 𝒟` adds to a family with its stored weighted columns the stored numerators
`resSL1Nat ℛ a p` and `resXANat ℛ a p` of the budgets of its field series (slots `16 i + p` of `256`
bits, the fields `a < 13` and `13 ≤ a < 25` in two literals), checked slot by slot. As in
`NavierStokes.Nonuniqueness.Determinant.ResidualRowBudgetStored`: `resSL1 ℛ a p / 2^132` bounds the
`ℓ¹` error of the field series `p` of the field `a` and `resXA ℛ a p / 2^122` its `ℓ¹` size at every
node `j ≤ 1806` (`seriesErrL1_le_resSL1`, `sum_abs_seriesEx_le_resXA`), and the numerators of the
row bounds and of the pressure row bounds over `2^552` and `2^232` are `resErrRowNat ℛ a k` and
`resErrYNat ℛ a k`. The budgets of the profile combinations are those of the route.
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualRows ResidualKernel

/-- A family with its stored weighted columns and the stored budgets of its field series: the
numerators `resSL1Nat` and `resXANat` of the fields `a < 13` (`sl1Lit0`, `xaLit0`) and
`13 ≤ a < 25` (`sl1Lit1`, `xaLit1`), slot `16 i + p` of `256` bits, checked slot by slot. -/
structure ResidualBudgets (𝒟 : TableFamily) extends ResidualStages 𝒟 where
  /-- The numerators `resSL1Nat` of the fields `a < 13`. -/
  sl1Lit0 : ℕ
  /-- The numerators `resSL1Nat` of the fields `13 ≤ a < 25`. -/
  sl1Lit1 : ℕ
  /-- The numerators `resXANat` of the fields `a < 13`. -/
  xaLit0 : ℕ
  /-- The numerators `resXANat` of the fields `13 ≤ a < 25`. -/
  xaLit1 : ℕ
  /-- The check of the budgets of the fields `a < 13`. -/
  fieldBudget_check0 : ∀ i : Fin 13, natAll 16 (fun p ↦
    Nat.beq (slot 256 (16 * i + p) sl1Lit0) (resSL1Nat toResidualStages (0 + i) p) &&
      Nat.beq (slot 256 (16 * i + p) xaLit0) (resXANat toResidualStages (0 + i) p)) = true
  /-- The check of the budgets of the fields `13 ≤ a < 25`. -/
  fieldBudget_check1 : ∀ i : Fin 12, natAll 16 (fun p ↦
    Nat.beq (slot 256 (16 * i + p) sl1Lit1) (resSL1Nat toResidualStages (13 + i) p) &&
      Nat.beq (slot 256 (16 * i + p) xaLit1) (resXANat toResidualStages (13 + i) p)) = true

variable {𝒟 : TableFamily} (ℛ : ResidualBudgets 𝒟)

/-- The stored numerator over `2^132` of the bound of `seriesErrL1` of the series `p` of the field
`a`. -/
def resSL1 (a p : ℕ) : ℕ :=
  cond (Nat.blt a 13) (slot 256 (16 * a + p) ℛ.sl1Lit0) (slot 256 (16 * (a - 13) + p) ℛ.sl1Lit1)

/-- The stored numerator over `2^122` of the bound of the `ℓ¹` size of the series `p` of the field
`a`. -/
def resXA (a p : ℕ) : ℕ :=
  cond (Nat.blt a 13) (slot 256 (16 * a + p) ℛ.xaLit0) (slot 256 (16 * (a - 13) + p) ℛ.xaLit1)

/-- The stored budgets of the field series are their numerators. -/
theorem resSL1_resXA_eq {a p : ℕ} (ha : a < 25) (hp : p < 16) :
    resSL1 ℛ a p = resSL1Nat ℛ.toResidualStages a p ∧ resXA ℛ a p = resXANat ℛ.toResidualStages a p
        := by
  unfold resSL1 resXA
  by_cases h : a < 13
  · have hc := natAll_spec (ℛ.fieldBudget_check0 ⟨a, h⟩) hp
    rw [Bool.and_eq_true] at hc
    simp only [show Nat.blt a 13 = true from Nat.blt_eq.mpr h, Bool.cond_true]
    exact ⟨(Nat.eq_of_beq_eq_true hc.1).trans (by rw [Nat.zero_add]),
      (Nat.eq_of_beq_eq_true hc.2).trans (by rw [Nat.zero_add])⟩
  · have hc := natAll_spec (ℛ.fieldBudget_check1 ⟨a - 13, by omega⟩) hp
    rw [Bool.and_eq_true] at hc
    simp only [show Nat.blt a 13 = false from Bool.eq_false_iff.mpr fun h' ↦ h (Nat.blt_eq.mp h'),
      Bool.cond_false]
    have e : 13 + (a - 13) = a := by omega
    exact ⟨(Nat.eq_of_beq_eq_true hc.1).trans (by rw [e]),
      (Nat.eq_of_beq_eq_true hc.2).trans (by rw [e])⟩

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The `ℓ¹` errors of the field series**, stored. -/
theorem seriesErrL1_le_resSL1 {a : ℕ} (ha : a < 25) {p : ℕ} (hp : p < 16) :
    seriesErrL1 (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun v l ↦ (stageErrNum ℛ.toResidualStages a v l : ℝ) / 2 ^ 12)
            (fun n ↦ resNodeConst n (resBeta j)) ncErr p ≤
      (resSL1 ℛ a p : ℝ) / 2 ^ 132 := by
  rw [(resSL1_resXA_eq ℛ ha hp).1]
  exact seriesErrL1_le_nat ℛ.toResidualStages hj ha hp

/-- **The `ℓ¹` sizes of the field series**, stored. -/
theorem sum_abs_seriesEx_le_resXA {a : ℕ} (ha : a < 25) {p : ℕ} (hp : p < 16) :
    ∑ u ∈ range (fLen p), |seriesEx (fun v l ↦ resStage ℛ.toResidualData a v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) p u| ≤ (resXA ℛ a p : ℝ) / 2 ^ 122 := by
  rw [(resSL1_resXA_eq ℛ ha hp).2]
  exact sum_abs_seriesEx_le_nat ℛ.toResidualStages hj ha hp

end Node

/-- The numerator over `2^552` of the row bound of the component `k < 3` of the field `a`. -/
def resErrRowNat (a k : ℕ) : ℕ := rowL1Nat k (resSL1 ℛ a) (resXA ℛ a) resCL1 resCA

/-- The numerator over `2^232` of the pressure row bound `(150 + SL1 / 2^52) / 2^48` of the
component `k < 2` of the field `a`. -/
def resErrYNat (a k : ℕ) : ℕ := 150 * 2 ^ 184 + resSL1 ℛ a (14 + k)

end NavierStokes.Nonuniqueness.Shifted
