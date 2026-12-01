/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.AmplitudeLowStage

public import AffineCore.Gauge.Proofs.TiltBlend.Ladders

/-!
# Proposition 4.11, row E5: the previous tilt in the blend

For a stage `l ≥ 3`, the tilt `φ_{l-1}` of the previous layer during the blend `[t_a, t_1]` is
laddered to order `n + 1` with size `ε s_l` and weight `s_l` at stage `l`
(`TiltBlendStatement.proof`). The second and third older families are bounded by `blFam2_le` and
`blFam3_le` and their numerators by `blRatioF2` and `blRatioF3`, which with the top and first
families give the ratio bound `blRatio`. The ladders of the five-factor products, the blend
velocity and the integration step are in `AffineCore.Gauge.Proofs.TiltBlend.Ladders`.
-/

public section

noncomputable section
open Set
open scoped ContDiff
namespace AffineCore
namespace TiltBlendStatement
open Ladders TimeRegularity MasterRun LadderAux

/-- The second older family term is at most `10 · (1/2) T_Ω T22 T_tan`. -/
private theorem blFam2_le (run : MasterRun) (H : run.Facts) (l i : ℕ) :
    ∏ s : Fin 5, blSs2 run l i s + ∑ j ∈ Finset.range (l + 1), blAmpG2 run l i j ≤
      (5 + 5) * (1 / 2 * run.TOm l i * run.T22 l i l *
        hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l)) := by
  have hF : 0 ≤ (1 + run.eps) * run.W.Cvth * run.s (i + 1) :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _)
  have hTop0 : 0 ≤ blSTop run l := by
    unfold blSTop
    exact add_nonneg (mul_nonneg H.eps_nonneg (H.s_nonneg l))
        (mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg l))
  have hS0 : ∀ s, 0 ≤ blSs2 run l i s := by
    intro s
    fin_cases s <;> simp only [blSs2, one_div, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        inv_nonneg, Nat.ofNat_nonneg, Fin.mk_one, Matrix.cons_val_one, zero_le_one, Fin.reduceFinMk,
        Matrix.cons_val, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left] <;>
      first
        | exact mul_nonneg (run.CW_nonneg H) (H.sig_pos _).le
        | exact hTop0
        | nlinarith [hF]
  have hT : ∀ s, hatS (blSs2 run l i s) (Ladder.ofFn run.X (blAs2 run l i s) l) ≤
      blTs2 run l i s := by
    intro s
    fin_cases s <;>
      simp [blSs2, blTs2, blAs2, MasterRun.TOm, MasterRun.T22, blHatS_one, blHatS_const]
  have hh := LadderMem.hatS_prod_ofFn_le (X := run.X) (l := l) hS0 hT
  have hcard : (Fintype.card (Fin 5) : ℝ) = 5 := by simp
  rw [hcard] at hh
  have hprod : ∏ s, blTs2 run l i s = 1 / 2 * run.TOm l i * run.T22 l i l *
      hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l) := by
    simp [blTs2, Fin.prod_univ_five]
  have hP := hprod ▸ (le_hatS_left _ _).trans hh
  have hA : ∑ j ∈ Finset.range (l + 1), blAmpG2 run l i j ≤
      5 * (1 / 2 * run.TOm l i * run.T22 l i l *
      hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l)) := by
    have := (le_hatS_right _ _).trans hh
    rw [Ladder.ampSum_ofFn, hprod] at this
    exact this
  linarith

/-- The third older family term is at most `10 · (1/2) T_Ω T22 T_tan` with the previous tilt. -/
private theorem blFam3_le (run : MasterRun) (H : run.Facts) (l i : ℕ) :
    ∏ s : Fin 5, blSs3 run l i s + ∑ j ∈ Finset.range (l + 1), blAmpG3 run l i j ≤
      (5 + 5) * (1 / 2 * run.TOm l i * run.T22 l i (l - 1) *
        hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l)) := by
  have hF : 0 ≤ (1 + run.eps) * run.W.Cvth * run.s (i + 1) :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _)
  have hP0 : 0 ≤ run.eps * run.s l := mul_nonneg H.eps_nonneg (H.s_nonneg l)
  have hS0 : ∀ s, 0 ≤ blSs3 run l i s := by
    intro s
    fin_cases s <;> simp only [blSs3, one_div, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        inv_nonneg, Nat.ofNat_nonneg, Fin.mk_one, Matrix.cons_val_one, zero_le_one, Fin.reduceFinMk,
        Matrix.cons_val, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left] <;>
      first
        | exact mul_nonneg (run.CW_nonneg H) (H.sig_pos _).le
        | exact hP0
        | nlinarith [hF, hP0]
  have hT : ∀ s, hatS (blSs3 run l i s) (Ladder.ofFn run.X (blAs3 run l i s) l) ≤
      blTs3 run l i s := by
    intro s
    fin_cases s <;>
      simp [blSs3, blTs3, blAs3, MasterRun.TOm, MasterRun.T22, blHatS_one, blHatS_const]
  have hh := LadderMem.hatS_prod_ofFn_le (X := run.X) (l := l) hS0 hT
  have hcard : (Fintype.card (Fin 5) : ℝ) = 5 := by simp
  rw [hcard] at hh
  have hprod : ∏ s, blTs3 run l i s = 1 / 2 * run.TOm l i * run.T22 l i (l - 1) *
      hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l) := by
    simp [blTs3, Fin.prod_univ_five]
  have hP := hprod ▸ (le_hatS_left _ _).trans hh
  have hA : ∑ j ∈ Finset.range (l + 1), blAmpG3 run l i j ≤
      5 * (1 / 2 * run.TOm l i * run.T22 l i (l - 1) *
      hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l)) := by
    have := (le_hatS_right _ _).trans hh
    rw [Ladder.ampSum_ofFn, hprod] at this
    exact this
  linarith

/-- The closing bound for the second and third families from their term bounds. -/
private theorem blFam23_close (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 3 ≤ l)
    {fam : ℕ → ℝ} {wOm wPair : ℕ → ℝ} {wTan : ℝ}
    (hF : ∀ i ∈ blIdx l, fam i ≤ (5 + 5) * (1 / 2 * wOm i * wPair i * wTan))
    (hB0 : ∀ i ∈ blIdx l, 0 ≤ wPair i) (hC0 : 0 ≤ wTan)
    (hA : ∀ i ∈ blIdx l, wOm i ≤
      (MasterPhi.gauge run.phiEnv + MasterPhi.gauge run.phiEnv) * run.sig i)
    (hB : ∀ i ∈ blIdx l, wPair i ≤ 2 * MasterPhi.gauge run.phiEnv *
      (MasterPhi.gauge run.phiEnv + 2 * MasterPhi.gauge run.phiEnv) * run.s (i + 1))
    (hC : wTan ≤ 4 * MasterPhi.gauge run.phiEnv * run.s l) :
    ∑ i ∈ blIdx l, fam i ≤ MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) := by
  obtain ⟨hεG, h1εG, hCWG, hCvG, hCsG⟩ := blLetters run H
  have hG4 := blFour_le_gauge run H
  set G := MasterPhi.gauge run.phiEnv
  have hε := H.eps_nonneg
  have hsl := H.s_nonneg l
  have hX := (H.X_pos l).le
  have hi : ∀ i ∈ blIdx l, fam i ≤
      (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 * (run.s l * (run.sig i * run.s (i + 1))) := by
    intro i hi
    have hσ := (H.sig_pos i).le
    have hs' := H.s_nonneg (i + 1)
    refine (hF i hi).trans ?_
    have hprod : wOm i * wPair i * wTan ≤
        ((G + G) * run.sig i) * (2 * G * (G + 2 * G) * run.s (i + 1)) * (4 * G * run.s l) :=
      mul_le_mul (mul_le_mul (hA i hi) (hB i hi) (hB0 i hi) (by positivity)) hC hC0 (by positivity)
    nlinarith
  refine (Finset.sum_le_sum hi).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hS := blStrainSum_le run H hl
  have h7 : (4 : ℝ) ^ 7 ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG4 7
  calc (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 * (run.s l * ∑ i ∈ blIdx l, run.sig i * run.s (i + 1))
      ≤ (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 *
        (run.s l * ((1 + 2 * run.eps) * (run.eps * run.X l))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hsl) (by positivity)
    _ ≤ (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 * (run.s l * (G * (run.eps * run.X l))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1εG (mul_nonneg hε hX)) hsl) (by positivity)
    _ = ((5 + 5) * (2 * 2 * (2 * 3)) * G ^ 5) * (run.eps * (run.s l * run.X l)) := by ring
    _ ≤ G ^ 12 * (run.eps * (run.s l * run.X l)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε (mul_nonneg hsl hX))
        have : G ^ 12 = G ^ 7 * G ^ 5 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h7) (by positivity)

/-- The second older family numerator is at most `gauge^12 ε s_l X_l`. -/
private theorem blRatioF2 {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs2 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG2 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) := by
  obtain ⟨_, h1εG, hCWG, hCvG, hCsG⟩ := blLetters run H
  have hG4 := blFour_le_gauge run H
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine blFam23_close run H hl (wOm := fun i ↦ run.TOm l i) (wPair := fun i ↦ run.T22 l i l)
    (wTan := hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l))
    (fun i _ ↦ blFam2_le run H l i) (fun i _ ↦ ?_) ?_
    (fun i _ ↦ (AffineCore.AmplitudeLowStageStatement.V4_8_TOm_le run H l i).trans
      (mul_le_mul_of_nonneg_right (by linarith) (H.sig_pos i).le))
    (fun i hi ↦ ?_) ?_
  · exact (hatS_nonneg_of (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _))) _)
  · exact hatS_nonneg_of (mul_nonneg zero_le_two
        (add_nonneg (mul_nonneg H.eps_nonneg (H.s_nonneg l))
      (mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg l)))) _
  · obtain ⟨hi1, hi2⟩ : 1 ≤ i ∧ i + 2 ≤ l := by have h := Finset.mem_Icc.1 hi; omega
    exact (blT22_le run H hi1 (by omega)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith)
        (by linarith [run.Cvth_nonneg H, run.cSharpTheta_nonneg H])
        (by linarith)) (H.s_nonneg _))
  · exact (blTanTop_le run H (by omega)).trans (mul_le_mul_of_nonneg_right
      (by linarith [MasterRun.Facts.eps_le_inv run H]) (H.s_nonneg l))

/-- The third older family numerator is at most `gauge^12 ε s_l X_l`. -/
private theorem blRatioF3 {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs3 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG3 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) := by
  obtain ⟨_, h1εG, hCWG, hCvG, hCsG⟩ := blLetters run H
  have hG4 := blFour_le_gauge run H
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine blFam23_close run H hl (wOm := fun i ↦ run.TOm l i) (wPair := fun i ↦ run.T22 l i (l - 1))
    (wTan := hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l))
    (fun i _ ↦ blFam3_le run H l i) (fun i _ ↦ ?_) ?_
    (fun i _ ↦ (AffineCore.AmplitudeLowStageStatement.V4_8_TOm_le run H l i).trans
      (mul_le_mul_of_nonneg_right (by linarith) (H.sig_pos i).le))
    (fun i hi ↦ ?_) ?_
  · exact (hatS_nonneg_of (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _))) _)
  · exact hatS_nonneg_of (mul_nonneg zero_le_two (mul_nonneg H.eps_nonneg (H.s_nonneg l))) _
  · obtain ⟨hi1, hi2⟩ : 1 ≤ i ∧ i + 2 ≤ l := by have h := Finset.mem_Icc.1 hi; omega
    exact (blT22_le run H hi1 (by omega)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith)
        (by linarith [run.Cvth_nonneg H, run.cSharpTheta_nonneg H])
        (by linarith)) (H.s_nonneg _))
  · exact (blTanPhi_le run H l).trans (mul_le_mul_of_nonneg_right
      (by linarith [MasterRun.Facts.eps_le_inv run H]) (H.s_nonneg l))

/-- The ratio `(blSV + ∑ blAmpV) / X_l ≤ ρ s_l`. -/
private theorem blRatio {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    (blSV run l + ∑ j ∈ Finset.range (l + 1), blAmpV run l j) / run.X l ≤
      MasterPhi.rho run.phiEnv * run.s l :=
  blRatioOf H (blRatioTop H hl) (blRatioF1 H hl) (blRatioF2 H hl) (blRatioF3 H hl)

end TiltBlendStatement

open AffineCore.TiltBlendStatement in
/-- The leaf `V5_Bl` of Proposition 4.11 for every readout run. -/
theorem TiltBlendStatement.proof : TiltBlendStatement :=
  fun _run H _C _n _l hI hl ↦ blMainOf hI hl (blOde H hl) (blRatio H hl)

end AffineCore

end
