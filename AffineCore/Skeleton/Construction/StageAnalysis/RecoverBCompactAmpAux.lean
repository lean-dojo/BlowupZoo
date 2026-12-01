/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric

/-!
# Amplitude caps of the blend from its boxes

Helpers of `AffineCore.Construction.StageAnalysis.RecoverBCompactRootAux`. A state in the assumed
bands of the blend boxes has `|ψ|`, `|Θ_i|` and `|Ω_i|` below the caps of the compact set `confine`
(`psiMax`, `thetaCap`, `omegaCap`), provided the box edges fit inside the caps. One lemma per
quantity: the angle, the vorticities of the previous, older and newest layers, and the amplitudes of
the newest, previous and older layers.
-/

public section

noncomputable section
open Set

namespace AffineCore.Construction.StageAnalysis.RecoverBCompactAmpAux

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
open AffineCore.Skeleton.StageAux.BoxesGeneric

/-- A number in `[lo, hi]` with `-R ≤ lo` and `hi ≤ R` has absolute value at most `R`. -/
private theorem rbca_abs_le_of_mem {v lo hi R : ℝ} (h : lo ≤ v ∧ v ≤ hi) (hlo : -R ≤ lo)
    (hhi : hi ≤ R) :
    |v| ≤ R :=
  abs_le.2 ⟨hlo.trans h.1, h.2.trans hhi⟩

/-- In the blend boxes, `|ψ| ≤ psiMax` when the angle band `(1 ± psiTol) s_*` fits inside
`[-psiMax, psiMax]`. -/
theorem rbca_psi_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x)
    (hbud : -cB.conf.psiMax ≤ (1 - cB.psiTolA) * sStarAt pd ∧
      (1 + cB.psiTolA) * sStarAt pd ≤ cB.conf.psiMax) :
    |x.psi| ≤ cB.conf.psiMax := by
  have hb := bound_of_inAssumed_blend h (spec_psiB_mem cB pd j)
  simp only [specPsiB, psiSpec] at hb
  exact rbca_abs_le_of_mem hb hbud.1 hbud.2

/-- In the blend boxes, the previous layer's vorticity is within its cap when the box letter is
below `omegaK`. -/
theorem rbca_Omega_prev_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x) (hσ : 0 ≤ sigAt pd (j - 1))
    (hbud : cB.omPrevA ≤ cB.conf.omegaK) :
    |x.Omega (prevIdx j)| ≤ omegaCap cB.conf pd j (prevIdx j) := by
  have hb := bound_of_inAssumed_blend h (spec_OmegaPrevB_mem cB pd j)
  simp only [specOmegaPrevB] at hb
  have hne : ¬ ((prevIdx j).val = j) := by simp only [prevIdx]; omega
  rw [omegaCap, ite_eq_right hne]
  have hle : cB.omPrevA * sigAt pd (j - 1) ≤ cB.conf.omegaK * sigAt pd (j - 1) :=
    mul_le_mul_of_nonneg_right hbud hσ
  exact rbca_abs_le_of_mem hb (by simpa [prevIdx] using neg_le_neg hle)
    (by simpa [prevIdx] using hle)

/-- In the blend boxes, every older layer's vorticity is within its cap when the box letters lie in
`[-omegaK, omegaK]`. -/
theorem rbca_Omega_old_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x) (i : Fin (j - 1))
    (hσ : 0 ≤ sigAt pd i)
    (hbud : -cB.conf.omegaK ≤ cB.carried.omOldLoA ∧ cB.carried.omOldHiA ≤ cB.conf.omegaK) :
    |x.Omega ⟨i.val, by omega⟩| ≤ omegaCap cB.conf pd j ⟨i.val, by omega⟩ := by
  have hb := bound_of_inAssumed_blend h (spec_OmegaOld_mem_blend cB pd j i)
  simp only [spec_OmegaOld] at hb
  have hne : ¬ ((⟨i.val, by omega⟩ : Fin (j + 1)).val = j) := by simp only; omega
  rw [omegaCap, ite_eq_right hne]
  refine rbca_abs_le_of_mem hb ?_ ?_
  · have := mul_le_mul_of_nonneg_right hbud.1 hσ
    linarith
  · exact mul_le_mul_of_nonneg_right hbud.2 hσ

/-- In the blend boxes, the newest amplitude `|Θ|` is within `thetaTopK` times the target. -/
theorem rbca_Theta_top_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x)
    (htgt : 0 < (setupAt pd j).inp.target)
    (hbud : 0 ≤ cB.pTopLoA ∧ cB.pTopHiA ≤ cB.conf.thetaTopK) :
    |x.Theta (Fin.last j)| ≤ thetaCap cB.conf pd j (Fin.last j) := by
  have hb := bound_of_inAssumed_blend h (spec_PampTopB_mem cB pd j)
  simp only [specPampTopB, Readings.Pamp] at hb
  rw [thetaCap, ite_eq_left (Fin.val_last j)]
  rw [le_div_iff₀ htgt, div_le_iff₀ htgt] at hb
  rw [abs_le]
  constructor
  · nlinarith [hb.2, hbud.2, htgt.le]
  · nlinarith [hb.1, hbud.1, htgt.le]

/-- In the blend boxes, the newest vorticity is within its cap when `(1 + μ) u*` times the larger of
the amplitude edge and half the seed fits under the cap. -/
theorem rbca_Omega_top_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x)
    (htgt : 0 < (setupAt pd j).inp.target) (hus : 0 < ustarAt pd j) (hS : 0 < seedAmpAt pd j)
    (hμ : 0 ≤ 1 + cB.slopeMu)
    (hbud : (1 + cB.slopeMu) * ustarAt pd j
        * max (cB.pTopHiA * (setupAt pd j).inp.target) (seedAmpAt pd j / 2)
      ≤ omegaCap cB.conf pd j (Fin.last j)) :
    |x.Omega (Fin.last j)| ≤ omegaCap cB.conf pd j (Fin.last j) := by
  have hr := bound_of_inAssumed_blend h (spec_slopeRatioB_mem cB pd j)
  have hp := bound_of_inAssumed_blend h (spec_PampTopB_mem cB pd j)
  simp only [specSlopeRatioB, SlopeRatio.slopeRatio] at hr
  simp only [specPampTopB, Readings.Pamp] at hp
  refine le_trans ?_ hbud
  set D := ustarAt pd j * min (x.Theta (Fin.last j)) (-(seedAmpAt pd j / 2)) with hD
  have hmin : min (x.Theta (Fin.last j)) (-(seedAmpAt pd j / 2)) ≤ -(seedAmpAt pd j / 2) :=
    min_le_right _ _
  have hDneg : D < 0 := by
    rw [hD]; exact mul_neg_of_pos_of_neg hus (by linarith)
  have hm1 := le_max_left (cB.pTopHiA * (setupAt pd j).inp.target) (seedAmpAt pd j / 2)
  have hm2 := le_max_right (cB.pTopHiA * (setupAt pd j).inp.target) (seedAmpAt pd j / 2)
  have hDabs : |D| ≤ ustarAt pd j
      * max (cB.pTopHiA * (setupAt pd j).inp.target) (seedAmpAt pd j / 2) := by
    rw [hD, abs_mul, abs_of_pos hus]
    refine mul_le_mul_of_nonneg_left ?_ hus.le
    rw [abs_le]
    constructor
    · have hP : -x.Theta (Fin.last j) ≤ cB.pTopHiA * (setupAt pd j).inp.target := by
        have := hp.2; rwa [div_le_iff₀ htgt] at this
      rcases le_total (x.Theta (Fin.last j)) (-(seedAmpAt pd j / 2)) with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; linarith
    · exact hmin.trans (by linarith)
  have hratio : |x.Omega (Fin.last j) / D| ≤ 1 + cB.slopeMu := by
    rw [hD]
    exact abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  calc |x.Omega (Fin.last j)| = |x.Omega (Fin.last j) / D| * |D| := by
        rw [← abs_mul, div_mul_cancel₀ _ hDneg.ne]
    _ ≤ (1 + cB.slopeMu) * (ustarAt pd j
          * max (cB.pTopHiA * (setupAt pd j).inp.target) (seedAmpAt pd j / 2)) :=
        mul_le_mul hratio hDabs (abs_nonneg _) hμ
    _ = _ := by ring

/-- An amplitude from a ratio box: if `A_i / σ² ∈ [1 - tol, 1 + tol]` and `‖ζ_i‖ ≥ l0 > 0`, then
`|Θ_i| ≤ (1 + tol) σ² / (N_i l0)`. -/
private theorem rbca_Theta_of_ratio_box {m : ℕ} {P : Planting m} {x : StageState m} {i : Fin m}
    {sig tol l0 : ℝ}
    (hb : 1 - tol ≤ Readings.Aamp P x i / sig ^ 2 ∧ Readings.Aamp P x i / sig ^ 2 ≤ 1 + tol)
    (hsig : 0 < sig) (hN : 0 < P.Nlay i) (hl0 : 0 < l0) (hl : l0 ≤ ‖Readings.zeta P x i‖) :
    |x.Theta i| ≤ (1 + tol) * sig ^ 2 / (P.Nlay i * l0) := by
  have hpos : 0 < sig ^ 2 := by positivity
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos] at hb
  have hA : |Readings.Aamp P x i| ≤ (1 + tol) * sig ^ 2 :=
    abs_le.2 ⟨by nlinarith [hb.1], hb.2⟩
  have hden : 0 < P.Nlay i * l0 := mul_pos hN hl0
  rw [le_div_iff₀ hden]
  have hAeq : |Readings.Aamp P x i| = P.Nlay i * ‖Readings.zeta P x i‖ * |x.Theta i| := by
    simp only [Readings.Aamp, Readings.Pamp, abs_mul, abs_neg, abs_of_pos hN,
      abs_of_nonneg (norm_nonneg _)]
  calc |x.Theta i| * (P.Nlay i * l0) ≤ |x.Theta i| * (P.Nlay i * ‖Readings.zeta P x i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hN.le) (abs_nonneg _)
    _ = |Readings.Aamp P x i| := by rw [hAeq]; ring
    _ ≤ (1 + tol) * sig ^ 2 := hA

/-- In the blend boxes, the previous layer's amplitude is within `thetaMax` when the ratio-box cap
fits under it. -/
theorem rbca_Theta_prev_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x)
    (hσ : 0 < sigAt pd (j - 1))
    (hN : 0 < (setupAt pd j).P.Nlay (prevIdx j)) {l0 : ℝ} (hl0 : 0 < l0)
    (hl : l0 ≤ ‖Readings.zeta (setupAt pd j).P x (prevIdx j)‖)
    (hbud : (1 + cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2
      / ((setupAt pd j).P.Nlay (prevIdx j) * l0) ≤ cB.conf.thetaMax) :
    |x.Theta (prevIdx j)| ≤ thetaCap cB.conf pd j (prevIdx j) := by
  have hb := bound_of_inAssumed_blend h (spec_AratioPrev_mem_blend cB pd j)
  simp only [specAratioPrev] at hb
  have hne : ¬ ((prevIdx j).val = j) := by simp only [prevIdx]; omega
  rw [thetaCap, ite_eq_right hne]
  exact (rbca_Theta_of_ratio_box hb hσ hN hl0 hl).trans hbud

/-- In the blend boxes, every older layer's amplitude is within `thetaMax` when the ratio-box cap
fits under it. -/
theorem rbca_Theta_old_of_box {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes cB pd j).InAssumed x) (i : Fin (j - 1))
    (hσ : 0 < sigAt pd i)
    (hN : 0 < (setupAt pd j).P.Nlay ⟨i.val, by omega⟩) {l0 : ℝ} (hl0 : 0 < l0)
    (hl : l0 ≤ ‖Readings.zeta (setupAt pd j).P x ⟨i.val, by omega⟩‖)
    (hbud : (1 + cB.carried.aOldTolA) * sigAt pd i ^ 2
      / ((setupAt pd j).P.Nlay ⟨i.val, by omega⟩ * l0) ≤ cB.conf.thetaMax) :
    |x.Theta ⟨i.val, by omega⟩| ≤ thetaCap cB.conf pd j ⟨i.val, by omega⟩ := by
  have hb := bound_of_inAssumed_blend h (spec_AratioOld_mem_blend cB pd j i)
  simp only [spec_AratioOld] at hb
  have hne : ¬ ((⟨i.val, by omega⟩ : Fin (j + 1)).val = j) := by simp only; omega
  rw [thetaCap, ite_eq_right hne]
  exact (rbca_Theta_of_ratio_box hb hσ hN hl0 hl).trans hbud

end AffineCore.Construction.StageAnalysis.RecoverBCompactAmpAux
