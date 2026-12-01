/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodeRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageMagnitudes

/-!
# The row errors of a family at every node, for the exact first stage and node constants

For a family with its checked pairings (`ℛ : ResidualNodes 𝒟`), as in
`NavierStokes.Nonuniqueness.Determinant.ResidualGramNodeRows`: at every node `j ≤ 1806` the
hypotheses of the row error bounds hold for the exact first stage `resStage ℛ`, the profile stages
and the exact node constants, with the errors `stageErrNum ℛ / 2^12`, `profStageNum` and `ncErr`; so
the `ℓ¹` errors of the decoded residual rows are at most `rowL1` of the series and combination
quantities (`node_rowL1`), and those of the reduced pressure rows at most `150 + seriesErrL1 / 2^52`
(`node_pressL1`), and the residual Gram entries are within the split bound of the kernel sums
(`abs_residualGram_sub_le_of_rows`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis Finset ResidualRows
open CAS.Analysis

variable {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟)

/-- The exact first stage of the field `a` at the node `j`. -/
abbrev rgH {𝒟 : TableFamily} (ℛ : ResidualData 𝒟) (a j : ℕ) : ℕ → ℕ → ℝ :=
    fun v l ↦ resStage ℛ a v l (resBeta j)

/-- Its error bound. -/
abbrev rgδ {𝒟 : TableFamily} (ℛ : ResidualStages 𝒟) (a : ℕ) : ℕ → ℕ → ℝ :=
    fun v l ↦ (stageErrNum ℛ a v l : ℝ) / 2 ^ 12

/-- The first-stage values of the field `a` at the node `j` are within `rgδ` of `2^99` times the
exact first stage. -/
theorem rg_hH {𝒟 : TableFamily} (ℛ : ResidualStages 𝒟) {a j : ℕ}
    (ha : a < 25) : ∀ v < 15, ∀ l < 150,
    |(ℛ.kernel.stageVal (stAt ℛ.toResidualData j) a v l : ℝ) - 2 ^ 99 * rgH ℛ.toResidualData a j v
        l| ≤ rgδ ℛ a v l :=
  fun _ hv _ hl ↦ abs_stageVal_sub_le_num ℛ j ha hv hl

/-- **The `ℓ¹` error of a decoded residual row at every node.** -/
theorem node_rowL1 {j : ℕ} (hj : j ≤ 1806) {a : ℕ} (ha : a < 25) {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (rLen k), |(nodeXi (stAt ℛ.toResidualData j) (pstAt j) j a k t : ℝ) / 2 ^ 48 -
        resEx (resXEx ℛ.toResidualData a (resBeta j) k) (resGEx (resBeta j))
            (resFEx ℛ.toResidualData a (resBeta j)) k t| ≤
      rowL1 k (seriesErrL1 (rgH ℛ.toResidualData a j) (rgδ ℛ.toResidualStages a) (rgκ j) ncErr)
        (fun p ↦ ∑ u ∈ range (fLen p), |seriesEx (rgH ℛ.toResidualData a j) (rgκ j) p u|)
        (comboErrL1 (rgHA j) rgδA (rgκ j) ncErr)
        (fun g ↦ ∑ t ∈ range (gLen g), |comboEx (rgHA j) (rgκ j) g t|) := by
  have hc : residualRows.nodeCheck (stAt ℛ.toResidualData j) (pstAt j) j (ℛ.nodeLit j) = true :=
    ℛ.nodeLit_check (by omega)
  exact sum_abs_nodeXi_sub_resEx_le ℛ.toResidualData hc ha (rg_hH ℛ.toResidualStages ha) (rg_hHA j)
      (rg_hκ hj) hk

/-- **The `ℓ¹` error of a decoded reduced pressure row at every node.** -/
theorem node_pressL1 {j : ℕ} (hj : j ≤ 1806) {a : ℕ} (ha : a < 25) {k : ℕ} (hk : k < 2) :
    ∑ t ∈ range 300, |(nodeY (stAt ℛ.toResidualData j) j a k t : ℝ) / 2 ^ 48 - resFEx
        ℛ.toResidualData a (resBeta j) (14 + k) t| ≤
      (150 + seriesErrL1 (rgH ℛ.toResidualData a j) (rgδ ℛ.toResidualStages a) (rgκ j) ncErr (14 +
          k) / 2 ^ 52) / 2 ^ 48 := by
  have hc : residualRows.nodeCheck (stAt ℛ.toResidualData j) (pstAt j) j (ℛ.nodeLit j) = true :=
    ℛ.nodeLit_check (by omega)
  have h :=
      sum_abs_nodeY_sub_le (nodeCheck_field ℛ.toResidualData hc ha)
          (nodeCheck_seriesSpec ℛ.toResidualData hc ha (by omega))
    hk (rg_hH ℛ.toResidualStages ha) (rg_hκ hj)
  have e : ∀ t, |(nodeY (stAt ℛ.toResidualData j) j a k t : ℝ) / 2 ^ 48 - resFEx ℛ.toResidualData a
      (resBeta j) (14 + k) t| =
      |(nodeY (stAt ℛ.toResidualData j) j a k t : ℝ) - 2 ^ 48 * seriesEx (rgH ℛ.toResidualData a j)
          (rgκ j) (14 + k) t| / 2 ^ 48 := by
    intro t
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48), ← abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    congr 1
    unfold resFEx
    field_simp
  rw [sum_congr rfl fun t _ ↦ e t, ← sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

open MeasureTheory FiniteRank in
open scoped RealInnerProductSpace in
/-- **A residual Gram entry from node-independent row error bounds.** -/
theorem abs_residualGram_sub_le_of_rows {ex ey : ℝ}
    {a b : ℕ} (hab : a ≤ b) (hb : b < 25)
    (hR : ∀ j ≤ 1806, ∀ c ∈ ({a, b} : Set ℕ), ∀ k < 3,
      rowL1 k (seriesErrL1 (rgH ℛ.toResidualData c j) (rgδ ℛ.toResidualStages c) (rgκ j) ncErr)
        (fun p ↦ ∑ u ∈ range (fLen p), |seriesEx (rgH ℛ.toResidualData c j) (rgκ j) p u|)
        (comboErrL1 (rgHA j) rgδA (rgκ j) ncErr)
        (fun g ↦ ∑ t ∈ range (gLen g), |comboEx (rgHA j) (rgκ j) g t|) ≤ ex)
    (hP : ∀ j ≤ 1806, ∀ c ∈ ({a, b} : Set ℕ), ∀ k < 2,
      (150 + seriesErrL1 (rgH ℛ.toResidualData c j) (rgδ ℛ.toResidualStages c) (rgκ j) ncErr (14 +
          k) / 2 ^ 52) / 2 ^ 48 ≤ ey)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    |(∫ x, ⟪(𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN a).scale (fun k ↦ storedP ℛ.kernel a k) x,
        (𝒟.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN b).scale (fun k ↦ storedP ℛ.kernel b k) x⟫) -
        4 * Real.pi * 22 ^ 3 * kernelGram ℛ a b| ≤
      4 * Real.pi * 22 ^ 3 * residualGramErr
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a)
          (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a) (exactY 𝒟 a))
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) b) (exactY 𝒟 b)
          (exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) b) (exactY 𝒟 b))
        (kernelGram ℛ a a) (kernelGram ℛ b b) (kernelDefectSum ℛ a) (kernelDefectSum ℛ b)
        (kernelDefectAbs ℛ a) (kernelDefectAbs ℛ b) ex ey t t' := by
  have hmem : ∀ c ∈ ({a, b} : Set ℕ), c < 25 := by
    rintro c (rfl | rfl) <;> omega
  have hXc : ∀ c ∈ ({a, b} : Set ℕ), ∀ (n : Fin 613) (i : Fin 1807) (k : Fin 3),
      |exactX 𝒟
          (fun a ↦ storedP ℛ.kernel a) c n i k - kernelXA ℛ.toResidualData c n i k| ≤ ex ∧
              |kernelZA ℛ.toResidualData c n i k| ≤ ex := by
    intro c hc n i k
    have hi : (i : ℕ) ≤ 1806 := Nat.lt_succ_iff.mp i.isLt
    exact abs_kernelXA_le ℛ.toResidualData ((node_rowL1 ℛ hi (hmem c hc) k.isLt).trans
      (hR i hi c hc k k.isLt)) n
  have hYc : ∀ c ∈ ({a, b} : Set ℕ), ∀ (n : Fin 613) (i : Fin 1807) (k : Fin 3),
      |exactY 𝒟 c n i k - kernelYA ℛ.toResidualData c n i k| ≤ ey ∧ |kernelZyA ℛ.toResidualData c n
          i k| ≤ ey := by
    intro c hc n i k
    have hi : (i : ℕ) ≤ 1806 := Nat.lt_succ_iff.mp i.isLt
    exact abs_kernelYA_le ℛ.toResidualData (fun k' hk' ↦ (node_pressL1 ℛ hi (hmem c hc) hk').trans
      (hP i hi c hc k' hk')) n k
  exact abs_residualGram_sub_le ℛ (fun a ↦ storedP ℛ.kernel a)
      (fun a ↦ oddVelocityParity_storedP ℛ.kernel a) hab hb
    ht ht' (fun c hc n i k ↦ (hXc c hc n i k).1) (fun c hc n i k ↦ (hXc c hc n i k).2)
    (fun c hc n i k ↦ (hYc c hc n i k).1) (fun c hc n i k ↦ (hYc c hc n i k).2)

end NavierStokes.Nonuniqueness.Shifted
