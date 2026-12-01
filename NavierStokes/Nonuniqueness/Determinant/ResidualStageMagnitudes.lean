/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSums
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySums

/-!
# Magnitudes of the profile and family data of the residual kernel

The node-independent numbers of the row error budget of the residual kernel that do not depend on
the fields, from the checked literals of `Certificates/ResidualProfileSums` and
`NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySums`: the numerator of a
first-stage magnitude or error from the three weighted columns of its source (`resTrNum`; the
columns of a family of fields are `Shifted.resStageS`), the profile first-stage magnitudes
(`resProfS`, `profStageNum`, `profStageAbs_eq`, `abs_resProfStage_le_num`,
`abs_pstageVal_sub_le_num`) and the family magnitudes (`famAbsNum`, `famNnzNum`, `famL1Num`,
`famL1_le_num`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualKernel

/-! ### The first-stage numerators of a transform -/

/-- The numerator over `2^49` of `∑_m |d_m| w_m` for the transform `tr`, from the three columns:
the weights `transformMax tr` (`err = false`) or `modeErr tr` (`err = true`). -/
def resTrNum (err : Bool) (tr S0 S1 S2 : ℕ) : ℕ :=
  match tr with
  | 1 => 2 ^ 12 * S1
  | 2 => cond err (2 ^ 11 * S0 + S2) S2
  | 4 => 2 ^ 12 * (S0 + S1)
  | 5 => 2 ^ 12 * (S0 + S1)
  | _ => 2 ^ 12 * S0

/-! ### The profile first stage -/

/-- The weighted absolute column `j` (weights `1`, `2m + 1`) of the profile source `src` at the
column `l`, at the scale `2^136`. -/
def resProfS (src j l : ℕ) : ℕ := slot 256 (300 * src + (2 * l + j)) resProfLit

/-- The numerator over `2^136` of `profStageAbs v l`. -/
def profStageNum (v l : ℕ) : ℕ := resProfS (v / 2) (v % 2) l

/-- **The profile first-stage magnitudes.** `profStageAbs v l` is also the error sum of
`abs_pstageVal_sub_le`. -/
theorem profStageAbs_eq {v l : ℕ} (hv : v < 6) (hl : l < 150) :
    profStageAbs v l = (profStageNum v l : ℝ) / 2 ^ 136 := by
  have h : ∑ m ∈ range (residualKernel.pnrows (v / 2)), |resProfCoeff (v / 2) l m| *
      (resStageWt (v % 2) m : ℝ) = (slot 256 (300 * (v / 2) + (2 * l + v % 2)) resProfLit : ℝ) /
        2 ^ 136 :=
    sum_abs_resProfCoeff_of_check (resProfLit_check ⟨v / 2, by omega⟩) (by omega) hl
      (Nat.mod_lt _ (by norm_num))
  rw [profStageNum, resProfS, ← h, profStageAbs]
  refine sum_congr rfl fun m _ ↦ ?_
  congr 1
  rcases Nat.mod_two_eq_zero_or_one v with h2 | h2 <;> simp [h2, pmodeErr, resStageWt]

/-- The real profile first-stage values with the checked numerator, at every `β`. -/
theorem abs_resProfStage_le_num {v l : ℕ} (hv : v < 6) (hl : l < 150) (β : ℝ) :
    |resProfStage v l β| ≤ (profStageNum v l : ℝ) / 2 ^ 136 :=
  (abs_resProfStage_le v l β).trans (profStageAbs_eq hv hl).le

/-- The profile first-stage values against their real values with the checked error numerator:
within `profStageNum v l` of `2^198 resProfStage v l β_j`. -/
theorem abs_pstageVal_sub_le_num (j : ℕ) {v l : ℕ} (hv : v < 6) (hl : l < 150) :
    |(residualKernel.pstageVal (fun v ↦ residualKernel.profStage1 v j) v l : ℝ) -
        2 ^ 198 * resProfStage v l (resBeta j)| ≤ (profStageNum v l : ℝ) := by
  have h := abs_pstageVal_sub_le j hv hl
  rw [show ∑ m ∈ range (residualKernel.pnrows (v / 2)), |resProfCoeff (v / 2) l m| *
    pmodeErr (v % 2) m = profStageAbs v l from rfl, profStageAbs_eq hv hl] at h
  calc _ ≤ 2 ^ 136 * ((profStageNum v l : ℝ) / 2 ^ 136) := h
    _ = _ := by field_simp

/-! ### The families -/

/-- The checked sum `∑_u |resRowInt F l (2u + parity)|` of the row `l` of the family `F`. -/
def famAbsNum (F l : ℕ) : ℕ := slot 128 (150 * F + l) resFamAbsLit

/-- The checked number of nonzero numerators of the row `l` of the family `F`. -/
def famNnzNum (F l : ℕ) : ℕ := slot 16 (150 * F + l) resFamNnzLit

/-- The numerator over `2^53` of the bound of `famL1 F l`. -/
def famL1Num (F l : ℕ) : ℕ := 2 * famAbsNum F l + famNnzNum F l

/-- The numbers of nonzero numerators of the family rows are the checked ones. -/
theorem famNnz_eq : ∀ F < 18, ∀ l < 150, famNnz F l = famNnzNum F l :=
  fun F hF _ hl ↦ (famNumbers_of_check (resFamLit_check ⟨F, hF⟩) hF hl).2

/-- The absolute sums of the family rows are the checked ones. -/
theorem sum_abs_resRowInt_eq_num : ∀ F < 18, ∀ l < 150,
    ∑ u ∈ range (resFamLen F), |(resRowInt F l (2 * u + resPar F) : ℝ)| = famAbsNum F l :=
  fun F hF _ hl ↦ (famNumbers_of_check (resFamLit_check ⟨F, hF⟩) hF hl).1

/-- **The family magnitudes.** -/
theorem famL1_le_num : ∀ F < 18, ∀ l < 150, famL1 F l ≤ (famL1Num F l : ℝ) / 2 ^ 53 := by
  intro F hF l hl
  have h := famL1_le hF hl
  rw [sum_abs_resRowInt_eq_num F hF l hl, famNnz_eq F hF l hl] at h
  calc _ ≤ _ := h
    _ = _ := by rw [famL1Num]; push_cast; ring

end NavierStokes.Nonuniqueness.Determinant
