/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFinal
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramNodeRows

/-!
# The residual Gram enclosure of a family less its tables

`ResidualCertificate 𝒟` adds to the Gram enclosures of a family the parameters of the final
enclosure: for every pair `a ≤ b < 25` (slot `b(b+1)/2 + a`) the parameters `t`, `t'` of the
Cauchy-Schwarz splits at the scale `2^24` (`tLits`, `tpLits`) and the entry error at `2^120`
(`errLits`), and for every field the a priori bound of the diagonal split form at `2^120`
(`diagLits`). When they pass the rational checks `finalDiagCheck ℛ` and `finalPairCheck ℛ`, the
Gram entries `∫ ⟪R_a - T_{Q_a}, R_b - T_{Q_b}⟫` of the fields `𝒟.fieldN a` at the refined
profile, with the pressure multiplier `-1` and the subtracted tables `Q_a = storedP ℛ a`, are within
`4π 22³ (finalErr ℛ a b + gramRad / 2^80)` of `4π 22³ gramCenter ℛ a b / 2^80`
(**`residualGram_enclosure`**); the stored fields of the determinant route are an instance
(`Shifted.Zero.residualCertificate`, `Shifted.Zero.frozenResidualGram_enclosure`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open MeasureTheory PDE.Analysis Finset FiniteRank ResidualRows
open CAS.Analysis
open scoped RealInnerProductSpace

/-- The Gram enclosures of a family with the parameters of its final enclosure: for every pair
`a ≤ b < 25` (slot `b(b+1)/2 + a`) the parameters `t`, `t'` of the Cauchy-Schwarz splits at the
scale `2^24` and the entry error at `2^120`, and for every field the a priori bound of its diagonal
split form at `2^120`. -/
structure ResidualCertificate (𝒟 : TableFamily) extends ResidualGrams 𝒟 where
  /-- The parameters `t` of the pairs at the scale `2^24`. -/
  tLits : List ℕ
  /-- The parameters `t'` of the pairs at the scale `2^24`. -/
  tpLits : List ℕ
  /-- The a priori bounds of the diagonal split forms at the scale `2^120`. -/
  diagLits : List ℕ
  /-- The entry errors of the pairs at the scale `2^120`. -/
  errLits : List ℕ

variable {𝒟 : TableFamily} (ℛ : ResidualCertificate 𝒟)

/-- The upper bound of the kernel Gram sum `a a`. -/
def finalK {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) (a : ℕ) : ℚ :=
    ((gramCenter ℛ a a : ℚ) + gramRad) / 2 ^ 80

/-- The lower bound of the kernel defect sum of `a`. -/
def finalD {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) (a : ℕ) : ℚ :=
    ((defCenter ℛ a : ℚ) - defRad) / 2 ^ 80

/-- The upper bound of the absolute kernel defect sum of `a`. -/
def finalP {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) (a : ℕ) : ℚ := (defAbsHi ℛ a : ℚ) / 2 ^ 80

/-- The largest row bound of the field `c`. -/
def finalRowMax {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (c : ℕ) : ℕ :=
    max (resErrRow ℛ c 0) (max (resErrRow ℛ c 1) (resErrRow ℛ c 2))

/-- The largest pressure row bound of the field `c`. -/
def finalYMax {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (c : ℕ) : ℕ :=
    max (resErrY ℛ c 0) (resErrY ℛ c 1)

/-- The velocity node error of the pair. -/
def finalEx {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (a b : ℕ) : ℚ :=
    (max (finalRowMax ℛ a) (finalRowMax ℛ b) : ℕ) / 2 ^ 80

/-- The pressure node error of the pair. -/
def finalEy {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (a b : ℕ) : ℚ :=
    (max (finalYMax ℛ a) (finalYMax ℛ b) : ℕ) / 2 ^ 80

/-- The parameter `t` of the pair. -/
def finalT (a b : ℕ) : ℚ := (ℛ.tLits.getD (finalIdx a b) 0 : ℕ) / 2 ^ 24

/-- The parameter `t'` of the pair. -/
def finalTp (a b : ℕ) : ℚ := (ℛ.tpLits.getD (finalIdx a b) 0 : ℕ) / 2 ^ 24

/-- The a priori bound of the diagonal split form of `a`. -/
def finalG (a : ℕ) : ℚ := (ℛ.diagLits.getD a 0 : ℕ) / 2 ^ 120

/-- The entry error of the pair, in kernel units. -/
def finalErr (a b : ℕ) : ℚ := (ℛ.errLits.getD (finalIdx a b) 0 : ℕ) / 2 ^ 120

/-- The checks of the diagonal bounds. -/
def finalDiagCheck : Bool := (List.range 25).all fun a ↦
  decide (0 < finalT ℛ a a) && decide (0 < finalTp ℛ a a) &&
    decide
        (finalK ℛ.toResidualGrams a + residualGramErrQ 0 0 (finalK ℛ.toResidualGrams a) (finalK
            ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a)
      (finalP ℛ.toResidualGrams a) (finalP ℛ.toResidualGrams a) (finalEx ℛ.toResidualRowBudgets a a)
          (finalEy ℛ.toResidualRowBudgets a a) (finalT ℛ a a) (finalTp ℛ a a) ≤
        (1 - thetaEtaQ) * finalG ℛ a)

/-- The checks of the entry errors. -/
def finalPairCheck : Bool := (List.range 25).all fun b ↦ (List.range (b + 1)).all fun a ↦
  decide (0 < finalT ℛ a b) && decide (0 < finalTp ℛ a b) &&
    decide
        (residualGramErrQ (finalG ℛ a) (finalG ℛ b) (finalK ℛ.toResidualGrams a) (finalK
            ℛ.toResidualGrams b) (finalD ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams b)
      (finalP ℛ.toResidualGrams a) (finalP ℛ.toResidualGrams b) (finalEx ℛ.toResidualRowBudgets a b)
          (finalEy ℛ.toResidualRowBudgets a b) (finalT ℛ a b) (finalTp ℛ a b) ≤ finalErr ℛ a b)

/-- The final parameters of a family pass the checks of the diagonal bounds and of the entry
errors. -/
structure ResidualCertificate.Checked : Prop where
  /-- The checks of the diagonal bounds. -/
  diag : finalDiagCheck ℛ = true
  /-- The checks of the entry errors. -/
  pair : finalPairCheck ℛ = true

/-- The diagonal checks of the final parameters at the field `a`. -/
theorem finalCheck_diag (hℛ : ℛ.Checked) {a : ℕ} (ha : a < 25) :
    0 < finalT ℛ a a ∧ 0 < finalTp ℛ a a ∧
      finalK ℛ.toResidualGrams a + residualGramErrQ 0 0 (finalK ℛ.toResidualGrams a)
          (finalK ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a)
              (finalP ℛ.toResidualGrams a)
        (finalP ℛ.toResidualGrams a) (finalEx ℛ.toResidualRowBudgets a a)
            (finalEy ℛ.toResidualRowBudgets a a) (finalT ℛ a a) (finalTp ℛ a a) ≤
        (1 - thetaEtaQ) * finalG ℛ a := by
  have h := hℛ.diag
  unfold finalDiagCheck at h
  have h' := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- The entry checks of the final parameters at the pair `a ≤ b`. -/
theorem finalCheck_pair (hℛ : ℛ.Checked) {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    0 < finalT ℛ a b ∧ 0 < finalTp ℛ a b ∧
      residualGramErrQ (finalG ℛ a) (finalG ℛ b) (finalK ℛ.toResidualGrams a)
          (finalK ℛ.toResidualGrams b) (finalD ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams b)
        (finalP ℛ.toResidualGrams a) (finalP ℛ.toResidualGrams b)
            (finalEx ℛ.toResidualRowBudgets a b) (finalEy ℛ.toResidualRowBudgets a b) (finalT ℛ a b)
                (finalTp ℛ a b) ≤
        finalErr ℛ a b := by
  have h := hℛ.pair
  unfold finalPairCheck at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_range.mpr hb)) a
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- The `ℓ¹` row errors of both fields of a pair at every node are at most the velocity node error
of the pair. -/
theorem finalRow_le {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) :
    ∀ j ≤ 1806, ∀ c ∈ ({a, b} : Set ℕ), ∀ k < 3,
      rowL1 k (seriesErrL1 (rgH ℛ.toResidualData c j) (rgδ ℛ.toResidualStages c) (rgκ j) ncErr)
        (fun p ↦ ∑ u ∈ range (fLen p), |seriesEx (rgH ℛ.toResidualData c j) (rgκ j) p u|)
        (comboErrL1 (rgHA j) rgδA (rgκ j) ncErr)
        (fun g ↦ ∑ t ∈ range (gLen g), |comboEx (rgHA j) (rgκ j) g t|) ≤
        ((finalEx ℛ a b : ℚ) : ℝ) := by
  intro j hj c hc k hk
  have hc25 : c < 25 := by rcases hc with rfl | rfl <;> omega
  refine (rowL1_node_le ℛ hj hc25 hk).trans ?_
  have hm : resErrRow ℛ c k ≤ max (finalRowMax ℛ a) (finalRowMax ℛ b) := by
    have h1 : resErrRow ℛ c k ≤ finalRowMax ℛ c := by
      unfold finalRowMax
      interval_cases k <;> omega
    rcases hc with rfl | rfl
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  unfold finalEx
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- The pressure row errors of both fields of a pair at every node are at most the pressure node
error of the pair. -/
theorem finalPress_le {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) :
    ∀ j ≤ 1806, ∀ c ∈ ({a, b} : Set ℕ), ∀ k < 2,
      (150 + seriesErrL1 (rgH ℛ.toResidualData c j) (rgδ ℛ.toResidualStages c) (rgκ j) ncErr (14 +
          k) / 2 ^ 52) / 2 ^ 48 ≤
        ((finalEy ℛ a b : ℚ) : ℝ) := by
  intro j hj c hc k hk
  have hc25 : c < 25 := by rcases hc with rfl | rfl <;> omega
  refine (errY_node_le ℛ hj hc25 hk).trans ?_
  have hm : resErrY ℛ c k ≤ max (finalYMax ℛ a) (finalYMax ℛ b) := by
    have h1 : resErrY ℛ c k ≤ finalYMax ℛ c := by
      unfold finalYMax
      interval_cases k <;> omega
    rcases hc with rfl | rfl
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  unfold finalEy
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- The diagonal kernel Gram sum is at most its upper bound `finalK`. -/
theorem kernelGram_le_finalK {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) {a : ℕ}
    (ha : a < 25) : kernelGram ℛ.toResidualNodes a a ≤ (finalK ℛ a : ℝ) := by
  have h := (abs_le.mp (abs_kernelGram_sub_le ℛ le_rfl ha)).2
  unfold finalK; push_cast; linarith

/-- The kernel defect sum is at least its lower bound `finalD`. -/
theorem finalD_le_kernelDefectSum {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) {a : ℕ} (ha : a < 25) :
    (finalD ℛ a : ℝ) ≤ kernelDefectSum ℛ.toResidualNodes a := by
  have h := (abs_le.mp (abs_kernelDefectSum_sub_le ℛ ha)).1
  unfold finalD; push_cast; linarith

/-- The absolute kernel defect sum is at most its bound `finalP`. -/
theorem kernelDefectAbs_le_finalP {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟) {a : ℕ}
    (ha : a < 25) : kernelDefectAbs ℛ.toResidualNodes a ≤ (finalP ℛ a : ℝ) := by
  have h := kernelDefectAbs_le ℛ ha
  unfold finalP; push_cast; exact h

/-- The velocity node error of a pair is nonnegative. -/
theorem finalEx_nonneg {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (a b : ℕ) : (0 : ℝ) ≤
    ((finalEx ℛ a b : ℚ) : ℝ) := by
  unfold finalEx; positivity

/-- The pressure node error of a pair is nonnegative. -/
theorem finalEy_nonneg {𝒟 : TableFamily} (ℛ : ResidualRowBudgets 𝒟) (a b : ℕ) : (0 : ℝ) ≤
    ((finalEy ℛ a b : ℚ) : ℝ) := by
  unfold finalEy; positivity

/-- The split form of a field is `1 / (4π 22³)` times its residual Gram entry. -/
theorem integral_eq_splitForm_diag {𝒟 : TableFamily} (ℛ : ResidualData 𝒟) (a : ℕ) :
    (∫ x, ⟪(𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN a).scale (fun k ↦ storedP ℛ.kernel a k) x,
        (𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN a).scale (fun k ↦ storedP ℛ.kernel a k) x⟫) =
      4 * Real.pi * 22 ^ 3 *
        splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a)
          (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a) := by
  have hs : 0 < (𝒟.fieldN a).scale := by rw [TableFamily.fieldN_scale]; norm_num
  have hA : SpectralProfile.refinedCandidate.scale = (𝒟.fieldN a).scale := by
    rw [TableFamily.fieldN_scale]; rfl
  have hint := integral_inner_residual_sub_eq_splitForm SpectralProfile.refinedCandidate
    (𝒟.fieldN a) (𝒟.fieldN a) (oddVelocityParity_storedP ℛ.kernel a)
    (oddVelocityParity_storedP ℛ.kernel a)
    hs rfl hA (-1) (Nn := 1806) (P := 612) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [hint, TableFamily.fieldN_scale]
  rfl

/-- **The a priori bound of a diagonal split form.** -/
theorem splitForm_diag_le (hℛ : ℛ.Checked) {a : ℕ} (ha : a < 25) :
    splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
        (splitMix (-1) 1806) (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a)
        (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a) ≤ (finalG ℛ a : ℝ) := by
  obtain ⟨ht, htp, hchk⟩ := finalCheck_diag ℛ hℛ ha
  set Φ := splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806)
    (splitPress (-1) 1806) (splitMix (-1) 1806) (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a)
        (exactY 𝒟 a)
    (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a)
  have h :=
      abs_residualGram_sub_le_of_rows ℛ.toResidualNodes le_rfl ha
          (finalRow_le ℛ.toResidualRowBudgets le_rfl ha)
    (finalPress_le ℛ.toResidualRowBudgets le_rfl ha) (t := (finalT ℛ a a : ℝ))
        (t' := (finalTp ℛ a a : ℝ))
    (by exact_mod_cast ht) (by exact_mod_cast htp)
  rw [integral_eq_splitForm_diag ℛ.toResidualData a, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)] at h
  have h2 := le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)
  rw [residualGramErr_split] at h2
  have hQ := residualGramErr_le_Q (Ga := 0) (Gb := 0) (Ga' := 0) (Gb' := 0)
    (Ka := kernelGram ℛ.toResidualNodes a a) (Kb := kernelGram ℛ.toResidualNodes a a)
        (Da := kernelDefectSum ℛ.toResidualNodes a)
    (Db := kernelDefectSum ℛ.toResidualNodes a) (Pa := kernelDefectAbs ℛ.toResidualNodes a)
        (Pb := kernelDefectAbs ℛ.toResidualNodes a)
    (ex := ((finalEx ℛ.toResidualRowBudgets a a : ℚ) : ℝ))
        (ey := ((finalEy ℛ.toResidualRowBudgets a a : ℚ) : ℝ))
    (Ka' := finalK ℛ.toResidualGrams a) (Kb' := finalK ℛ.toResidualGrams a)
        (Da' := finalD ℛ.toResidualGrams a) (Db' := finalD ℛ.toResidualGrams a)
            (Pa' := finalP ℛ.toResidualGrams a)
    (Pb' := finalP ℛ.toResidualGrams a) (ex' := finalEx ℛ.toResidualRowBudgets a a)
        (ey' := finalEy ℛ.toResidualRowBudgets a a) (t := finalT ℛ a a)
    (t' := finalTp ℛ a a) (by norm_num) (by norm_num)
    (by linarith [kernelGram_le_finalK ℛ.toResidualGrams ha, finalD_le_kernelDefectSum
          ℛ.toResidualGrams ha])
    (by linarith [kernelGram_le_finalK ℛ.toResidualGrams ha, finalD_le_kernelDefectSum
          ℛ.toResidualGrams ha])
    (kernelDefectAbs_le_finalP ℛ.toResidualGrams ha)
        (kernelDefectAbs_le_finalP ℛ.toResidualGrams ha) (finalEx_nonneg ℛ.toResidualRowBudgets a a)
    (finalEy_nonneg ℛ.toResidualRowBudgets a a) le_rfl le_rfl ht htp
  have hchk' :
      ((finalK ℛ.toResidualGrams a + residualGramErrQ 0 0 (finalK ℛ.toResidualGrams a) (finalK
          ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a) (finalD ℛ.toResidualGrams a)
      (finalP ℛ.toResidualGrams a) (finalP ℛ.toResidualGrams a) (finalEx ℛ.toResidualRowBudgets a a)
          (finalEy ℛ.toResidualRowBudgets a a) (finalT ℛ a a) (finalTp ℛ a a) : ℚ) : ℝ) ≤
      (((1 - thetaEtaQ) * finalG ℛ a : ℚ) : ℝ) := by exact_mod_cast hchk
  push_cast at hchk'
  rw [← thetaEta_eq] at hchk'
  have hK := kernelGram_le_finalK ℛ.toResidualGrams ha
  have hη : thetaEta < 1 := thetaEta_lt_one
  have hab := (abs_le.mp h2).2
  nlinarith

/-- **The residual Gram enclosure of the fields of a family less their tables.** -/
theorem residualGram_enclosure (hℛ : ℛ.Checked) {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    |(∫ x, ⟪(𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN a).scale (fun k ↦ storedP ℛ.kernel a k) x,
        (𝒟.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN b).scale (fun k ↦ storedP ℛ.kernel b k) x⟫) -
        4 * Real.pi * 22 ^ 3 * ((gramCenter ℛ.toResidualGrams a b : ℝ) / 2 ^ 80)| ≤
      4 * Real.pi * 22 ^ 3 * ((finalErr ℛ a b : ℝ) + (gramRad : ℝ) / 2 ^ 80) := by
  have ha : a < 25 := by omega
  obtain ⟨ht, htp, hchk⟩ := finalCheck_pair ℛ hℛ hab hb
  have h :=
      abs_residualGram_sub_le_of_rows ℛ.toResidualNodes hab hb
          (finalRow_le ℛ.toResidualRowBudgets hab hb) (finalPress_le ℛ.toResidualRowBudgets hab hb)
    (t := (finalT ℛ a b : ℝ)) (t' := (finalTp ℛ a b : ℝ)) (by exact_mod_cast ht)
    (by exact_mod_cast htp)
  have hQ := residualGramErr_le_Q (Ga' := finalG ℛ a) (Gb' := finalG ℛ b)
    (Ka := kernelGram ℛ.toResidualNodes a a) (Kb := kernelGram ℛ.toResidualNodes b b)
        (Da := kernelDefectSum ℛ.toResidualNodes a)
    (Db := kernelDefectSum ℛ.toResidualNodes b) (Pa := kernelDefectAbs ℛ.toResidualNodes a)
        (Pb := kernelDefectAbs ℛ.toResidualNodes b)
    (ex := ((finalEx ℛ.toResidualRowBudgets a b : ℚ) : ℝ))
        (ey := ((finalEy ℛ.toResidualRowBudgets a b : ℚ) : ℝ))
    (Ka' := finalK ℛ.toResidualGrams a) (Kb' := finalK ℛ.toResidualGrams b)
        (Da' := finalD ℛ.toResidualGrams a) (Db' := finalD ℛ.toResidualGrams b)
            (Pa' := finalP ℛ.toResidualGrams a)
    (Pb' := finalP ℛ.toResidualGrams b) (ex' := finalEx ℛ.toResidualRowBudgets a b)
        (ey' := finalEy ℛ.toResidualRowBudgets a b) (t := finalT ℛ a b)
    (t' := finalTp ℛ a b) (splitForm_diag_le ℛ hℛ ha) (splitForm_diag_le ℛ hℛ hb)
    (by linarith [kernelGram_le_finalK ℛ.toResidualGrams ha, finalD_le_kernelDefectSum
          ℛ.toResidualGrams ha])
    (by linarith [kernelGram_le_finalK ℛ.toResidualGrams hb, finalD_le_kernelDefectSum
          ℛ.toResidualGrams hb])
    (kernelDefectAbs_le_finalP ℛ.toResidualGrams ha)
        (kernelDefectAbs_le_finalP ℛ.toResidualGrams hb) (finalEx_nonneg ℛ.toResidualRowBudgets a b)
    (finalEy_nonneg ℛ.toResidualRowBudgets a b) le_rfl le_rfl ht htp
  have hchk' :
      ((residualGramErrQ (finalG ℛ a) (finalG ℛ b) (finalK ℛ.toResidualGrams a) (finalK
          ℛ.toResidualGrams b) (finalD ℛ.toResidualGrams a)
      (finalD ℛ.toResidualGrams b) (finalP ℛ.toResidualGrams a) (finalP ℛ.toResidualGrams b)
          (finalEx ℛ.toResidualRowBudgets a b) (finalEy ℛ.toResidualRowBudgets a b) (finalT ℛ a b)
              (finalTp ℛ a b) :
      ℚ) : ℝ) ≤ ((finalErr ℛ a b : ℚ) : ℝ) := by exact_mod_cast hchk
  have hK := abs_kernelGram_sub_le ℛ.toResidualGrams hab hb
  have hc : (0 : ℝ) < 4 * Real.pi * 22 ^ 3 := by positivity
  calc _ ≤ |(∫ x, ⟪(𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0
            (-1) x - oddTableField (𝒟.fieldN a).scale (fun k ↦ storedP ℛ.kernel a k) x,
          (𝒟.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
            oddTableField (𝒟.fieldN b).scale (fun k ↦ storedP ℛ.kernel b k) x⟫) -
          4 * Real.pi * 22 ^ 3 * kernelGram ℛ.toResidualNodes a b| +
        |4 * Real.pi * 22 ^ 3 * kernelGram ℛ.toResidualNodes a b -
          4 * Real.pi * 22 ^ 3 * ((gramCenter ℛ.toResidualGrams a b : ℝ) / 2 ^ 80)| :=
              abs_sub_le _ _ _
    _ ≤ 4 * Real.pi * 22 ^ 3 * (finalErr ℛ a b : ℝ) +
        4 * Real.pi * 22 ^ 3 * ((gramRad : ℝ) / 2 ^ 80) := by
        refine add_le_add (h.trans (mul_le_mul_of_nonneg_left (hQ.trans hchk') hc.le)) ?_
        rw [← mul_sub, abs_mul, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left hK hc.le
    _ = _ := by ring

end NavierStokes.Nonuniqueness.Shifted
