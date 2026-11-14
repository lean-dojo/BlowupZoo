/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.PreCrossingCert

/-!
# Crossing windows from the pre-crossing certificates

The two theorems that turn a checked undressed pre-crossing certificate into facts about the run.
`pre_rows_of_cert₂` gives the crossing clause and W6 of `FlatWindowsUndressedODE` for every run
whose start `ψ₀ c₀` lies in the sub-box of the certificate. `pre_tight_of_cert₂` gives the sharper
facts the over-tilt certificates launch from: the crossing time between `sLo` and `sHi` and the
values of `Φ` and `r` at the crossing between the bounds read off phase B.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The undressed crossing clause and W6 from a pre-crossing certificate. If both phases chain and
check, `initBOK` and `preRowsOK` hold, and the run starts from a box point with
`ψ₀ c₀ ∈ [Clo, Chi0]`, then `s_v ∈ [1.90026, 1.90748]`, `σ ∈ [1.40024, 1.40752]`,
`r(s_v) ∈ [0.29240, 0.29652]` and `r ≤ 0.32` up to the crossing. -/
theorem pre_rows_of_cert₂ (tab : List HCell) (hs : TableSound tab)
    (A B : List PieceCert) (P : Array FixedInterval)
    (initA initB : Array FixedInterval) (Clo Chi0 sLo sHi : ℤ)
    (hP : P = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩])
    (hinitA : initA = #[⟨Clo, Chi0⟩, ⟨0, 0⟩])
    (hA : chainOK (preFieldA tab) initA A = true)
    (hApcs : ∀ pc ∈ A, checkPiece (preFieldA tab) P pc = true)
    (hB : chainOK (preFieldB tab) initB B = true)
    (hBpcs : ∀ pc ∈ B, checkPiece (preFieldB tab) P pc = true)
    (hinitB : initBOK A initB = true)
    (hrows : preRowsOK A B sLo sHi ThiM = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (hsb : (Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (Chi0 : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) :
    (R.sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧ coastSigma ψ₀ (R.x R.sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652) ∧
    (∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  obtain ⟨_, -⟩ := hIB.c₀_mem
  subst hP hinitA
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hhalf : ((ONE / 2 : ℤ) : ℝ) = 1 / 2 * 2 ^ 60 := by norm_num [ONE]
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hrows' := hrows
  simp only [preRowsOK, Bool.and_eq_true, decide_eq_true_eq] at hrows'
  obtain ⟨⟨⟨⟨⟨hAhead, hAcov⟩, hBhead⟩, hBcov⟩, hONEsLo, hsLosHi⟩, hmatch⟩ := hrows'
  split at hmatch
  swap
  · exact absurd hmatch Bool.false_ne_true
  rename_i hC lC lΦ hΦ lr hr hr6 e1 e2 e3 e4 e5 e6 e7
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨hsub, hsup⟩, hsLo1, hsHi1⟩, hΦ1, hΦ2⟩, hr1, hr2⟩, hW6⟩ := hmatch
  have hinitB' := hinitB
  simp only [initBOK, Bool.and_eq_true, decide_eq_true_eq] at hinitB'
  obtain ⟨-, hmatchB⟩ := hinitB'
  split at hmatchB
  swap
  · exact absurd hmatchB Bool.false_ne_true
  rename_i lC0 hC0 lΦ0 hΦ0 f1 f2 f3 f4
  simp only [decide_eq_true_eq] at hmatchB
  obtain ⟨hiC1, hiC2, hiΦ1, hiΦ2, hir1, hir2⟩ := hmatchB
  have hsubR : (hC : ℝ) * (ThiM : ℝ) < 2 ^ 60 * 2 ^ 60 := by
    have h := (Int.cast_lt (R := ℝ)).2 hsub
    push_cast at h; rw [hONE] at h; exact h
  have hsupR : (2 : ℝ) ^ 60 * 2 ^ 60 ≤ (lC : ℝ) * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hsup
    push_cast at h; rw [hONE] at h; exact h
  have hΦ2R : (hΦ : ℝ) * (ThiM : ℝ) ≤ ((FixedInterval.const 1.40752).lo : ℝ) * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hΦ2
    push_cast at h; rw [hONE] at h; exact h
  have hsLo1R : (((FixedInterval.const 1.90026).hi : ℤ) : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast hsLo1
  have hsHi1R : (sHi : ℝ) ≤ (((FixedInterval.const 1.90748).lo : ℤ) : ℝ) := by exact_mod_cast hsHi1
  have hΦ1R : (((FixedInterval.const 1.40024).hi : ℤ) : ℝ) ≤ (lΦ : ℝ) := by exact_mod_cast hΦ1
  have hr1R : (((FixedInterval.const 0.29240).hi : ℤ) : ℝ) ≤ (lr : ℝ) := by exact_mod_cast hr1
  have hr2R : (hr : ℝ) ≤ (((FixedInterval.const 0.29652).lo : ℤ) : ℝ) := by exact_mod_cast hr2
  have hW6R : (hr6 : ℝ) ≤ (((FixedInterval.const 0.32).lo : ℤ) : ℝ) := by exact_mod_cast hW6
  have hONEsLoR : (2 : ℝ) ^ 60 ≤ (sLo : ℝ) := by rw [← hONE]; exact_mod_cast hONEsLo
  have hsLosHiR : (sLo : ℝ) ≤ (sHi : ℝ) := by exact_mod_cast hsLosHi
  have hc1 := pre_rows_of_cert_const_aux 1.90026
  have hc2 := pre_rows_of_cert_const_aux 1.90748
  have hc3 := pre_rows_of_cert_const_aux 1.40024
  have hc4 := pre_rows_of_cert_const_aux 1.40752
  have hc5 := pre_rows_of_cert_const_aux 0.29240
  have hc6 := pre_rows_of_cert_const_aux 0.29652
  have hc7 := pre_rows_of_cert_const_aux 0.32
  have hc8 := pre_rows_of_cert_const_aux 0.0732
  have hc9 := pre_rows_of_cert_const_aux (1 / 10000)
  have hcT := pre_rows_of_cert_const_aux (1 + 1 / 30000 + 14 / 10000000000)
  have hq1 : ((1.90026 : ℚ) : ℝ) = (1.90026 : ℝ) := by norm_num
  have hq2 : ((1.90748 : ℚ) : ℝ) = (1.90748 : ℝ) := by norm_num
  have hq3 : ((1.40024 : ℚ) : ℝ) = (1.40024 : ℝ) := by norm_num
  have hq4 : ((1.40752 : ℚ) : ℝ) = (1.40752 : ℝ) := by norm_num
  have hq5 : ((0.29240 : ℚ) : ℝ) = (0.29240 : ℝ) := by norm_num
  have hq6 : ((0.29652 : ℚ) : ℝ) = (0.29652 : ℝ) := by norm_num
  have hq7 : ((0.32 : ℚ) : ℝ) = (0.32 : ℝ) := by norm_num
  have hq8 : ((0.0732 : ℚ) : ℝ) = (0.0732 : ℝ) := by norm_num
  have hq9 : ((1 / 10000 : ℚ) : ℝ) = (1 / 10000 : ℝ) := by norm_num
  have hqT : ((1 + 1 / 30000 + 14 / 10000000000 : ℚ) : ℝ) =
      (1 + 1 / 30000 + 14 / 10000000000 : ℝ) := by
    norm_num
  rw [hq1] at hc1; rw [hq2] at hc2; rw [hq3] at hc3; rw [hq4] at hc4; rw [hq5] at hc5
  rw [hq6] at hc6; rw [hq7] at hc7; rw [hq8] at hc8; rw [hq9] at hc9; rw [hqT] at hcT
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hψsq0 : 0 < ψ₀ ^ 2 := by positivity
  have hpOKB : (preSemB tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hpOKA : (preSemA tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hPmem : ∀ k : Fin 1, FixedInterval.mem ((fun _ : Fin 1 ↦ ψ₀ ^ 2) k)
      ((#[⟨0, (FixedInterval.const (1 / 10000)).hi⟩] : Array FixedInterval).getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    change (((0 : ℤ) : ℤ) : ℝ) ≤ ψ₀ ^ 2 * 2 ^ 60 ∧
        ψ₀ ^ 2 * 2 ^ 60 ≤ (((FixedInterval.const (1 / 10000)).hi : ℤ) : ℝ)
    refine ⟨by push_cast; positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_right hψsq h2pos.le).trans hc9.2
  have hThi_ge : (1 : ℝ) + 1 / 30000 + 14 / 10000000000 ≤ (ThiM : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ h2pos]; unfold ThiM; exact hcT.2
  have hT : tan ψ₀ / ψ₀ ≤ (ThiM : ℝ) / 2 ^ 60 := by
    have ht := (tan_ratio_bounds hψ hψ1).2
    have h4 : ψ₀ ^ 4 ≤ 1 / 100000000 := by
      have := mul_le_mul hψsq hψsq (sq_nonneg ψ₀) (by norm_num)
      rw [show ψ₀ ^ 4 = ψ₀ ^ 2 * ψ₀ ^ 2 by ring]; linarith only [this]
    linarith only [ht, h4, hψsq, hThi_ge]
  have hThi_pos : 0 < (ThiM : ℝ) / 2 ^ 60 := by linarith only [hThi_ge]
  obtain ⟨hxcA, hxdA⟩ := preRun_solvesA tab hs ⟨hIB, hΘ₀⟩ R
  have hs0A : ∀ pc, A.head? = some pc → (0 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc; rw [pre_rows_of_cert_head_aux hAhead pc hpc]; simp
  have hCzero : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΦzero : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hinitA' : ∀ i : Fin 2,
      FixedInterval.mem (xA R i 0)
        ((#[⟨Clo, Chi0⟩, ⟨0, 0⟩] : Array FixedInterval).getD i.val ⟨0, 0⟩) := by
    intro i
    fin_cases i
    · change (((Clo : ℤ) : ℤ) : ℝ) ≤ (R.x 0).C * 2 ^ 60 ∧ (R.x 0).C * 2 ^ 60 ≤ ((Chi0 : ℤ) : ℝ)
      rw [hCzero]
      exact ⟨(div_le_iff₀ h2pos).1 hsb.1, (le_div_iff₀ h2pos).1 hsb.2⟩
    · change (((0 : ℤ) : ℤ) : ℝ) ≤ (R.x 0).Φ * 2 ^ 60 ∧ (R.x 0).Φ * 2 ^ 60 ≤ (((0 : ℤ) : ℤ) : ℝ)
      rw [hΦzero]; simp
  have hTubeA := chainOK_sound (preFieldA tab) (preSemA tab hs) _ _ A hA hApcs
      (fun _ ↦ ψ₀ ^ 2) hpOKA hPmem
    0 hs0A R.sv (xA R) hxcA hxdA hinitA'
  obtain ⟨hhalf_sv, -, hr0, hr01, -, -⟩ := preRun_half ⟨hIB, hΘ₀⟩ R
  have hmemHalf : FixedInterval.mem (1 / 2 : ℝ) ⟨ONE / 2, ONE / 2⟩ := by
    change ((ONE / 2 : ℤ) : ℝ) ≤ 1 / 2 * 2 ^ 60 ∧ 1 / 2 * 2 ^ 60 ≤ ((ONE / 2 : ℤ) : ℝ)
    rw [hhalf]; exact ⟨le_rfl, le_rfl⟩
  have h0half : (0 : ℤ) ≤ ONE / 2 := by norm_num [ONE]
  have hAcov' : covers A (ONE / 2) (ONE / 2) = true :=
    pre_rows_of_cert_covers_mono_aux h0half le_rfl hAcov
  have hInA : InTube 2 A (xA R) (1 / 2) := hTubeA (1 / 2) ⟨by norm_num, hhalf_sv⟩
  obtain ⟨hsomeA, hsupA0, hinfA0⟩ :=
    supHi_infLo_sound A 0 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  obtain ⟨-, hsupA1, hinfA1⟩ := supHi_infLo_sound A 1 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  have hbC : tubeLo A 0 (1 / 2) ≤ (R.x (1 / 2)).C ∧ (R.x (1 / 2)).C ≤ tubeHi A 0 (1 / 2) :=
    tube_bounds_of_InTube A (xA R) (1 / 2) hInA hsomeA 0
  have hbΦ : tubeLo A 1 (1 / 2) ≤ (R.x (1 / 2)).Φ ∧ (R.x (1 / 2)).Φ ≤ tubeHi A 1 (1 / 2) :=
    tube_bounds_of_InTube A (xA R) (1 / 2) hInA hsomeA 1
  have hinitB' : ∀ i : Fin 3, FixedInterval.mem (xB R i (1 / 2)) (initB.getD i.val ⟨0, 0⟩) := by
    intro i
    fin_cases i
    · change (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).C * 2 ^ 60 ∧
        (R.x (1 / 2)).C * 2 ^ 60 ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h1 := (div_le_iff₀ h2pos).1 (hinfA0 lC0 f1)
      have h2 := (le_div_iff₀ h2pos).1 (hsupA0 hC0 f2)
      have h3 : (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lC0 : ℝ) := by exact_mod_cast hiC1
      have h4 : (hC0 : ℝ) ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiC2
      have m1 := mul_le_mul_of_nonneg_right hbC.1 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hbC.2 h2pos.le
      exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
    · change (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).Φ * 2 ^ 60 ∧
        (R.x (1 / 2)).Φ * 2 ^ 60 ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h1 := (div_le_iff₀ h2pos).1 (hinfA1 lΦ0 f3)
      have h2 := (le_div_iff₀ h2pos).1 (hsupA1 hΦ0 f4)
      have h3 : (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lΦ0 : ℝ) := by exact_mod_cast hiΦ1
      have h4 : (hΦ0 : ℝ) ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiΦ2
      have m1 := mul_le_mul_of_nonneg_right hbΦ.1 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hbΦ.2 h2pos.le
      exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
    · change (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ∧
        (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ≤ (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h3 : (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast hir1
      have h4 : (((FixedInterval.const 0.0732).hi : ℤ) : ℝ) ≤
          (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
        exact_mod_cast hir2
      have m1 : 0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 := mul_nonneg hr0 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hr01 h2pos.le
      push_cast at h3
      exact ⟨h3.trans m1, (m2.trans hc8.2).trans h4⟩
  obtain ⟨hxcB, hxdB⟩ := preRun_solvesB tab hs ⟨hIB, hΘ₀⟩ R
  have hs0B : ∀ pc, B.head? = some pc → (1 / 2 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc
    rw [pre_rows_of_cert_head_aux hBhead pc hpc, hhalf, mul_div_assoc, div_self h2pos.ne', mul_one]
  have hTubeB := chainOK_sound (preFieldB tab) (preSemB tab hs) _ initB B hB hBpcs
      (fun _ ↦ ψ₀ ^ 2) hpOKB
    hPmem (1 / 2) hs0B R.sv (xB R) (fun i ↦ (hxcB i).mono (Icc_subset_Icc_left (by norm_num)))
    (fun i u hu ↦ hxdB i u ⟨lt_trans (by norm_num) hu.1, hu.2⟩) hinitB'
  have hhalfONE : ONE / 2 ≤ ONE := by norm_num [ONE]
  have hcov1 : covers B ONE sLo = true := pre_rows_of_cert_covers_mono_aux hhalfONE hsLosHi hBcov
  have hcov2 : covers B sHi sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans (hONEsLo.trans hsLosHi)) le_rfl hBcov
  have hcov3 : covers B sLo sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans hONEsLo) le_rfl hBcov
  have hmemB : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ (sHi : ℝ) / 2 ^ 60 →
      FixedInterval.mem s ⟨ONE / 2, sHi⟩ := by
    intro s h1 h2
    change ((ONE / 2 : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    rw [hhalf]
    exact ⟨mul_le_mul_of_nonneg_right h1 h2pos.le, (le_div_iff₀ h2pos).1 h2⟩
  have h1sLo : (1 : ℝ) ≤ (sLo : ℝ) / 2 ^ 60 := by rw [le_div_iff₀ h2pos, one_mul]; exact hONEsLoR
  have hsLosHi' : (sLo : ℝ) / 2 ^ 60 ≤ (sHi : ℝ) / 2 ^ 60 :=
    (div_le_div_iff_of_pos_right h2pos).2 hsLosHiR
  have htubeC : ∀ s ∈ Icc 0 R.sv, s ≤ (sHi : ℝ) / 2 ^ 60 →
      (if (1 / 2 : ℝ) ≤ s then tubeLo B 0 s else (R.x s).C) ≤ (R.x s).C ∧
      (R.x s).C ≤ (if (1 / 2 : ℝ) ≤ s then tubeHi B 0 s else (R.x s).C) := by
    intro s hs hsE
    by_cases h12 : (1 / 2 : ℝ) ≤ s
    · rw [ite_eq_left h12, ite_eq_left h12]
      obtain ⟨hsome, -, -⟩ := supHi_infLo_sound B 0 (ONE / 2) sHi hBcov s (hmemB s h12 hsE)
      exact tube_bounds_of_InTube B (xB R) s (hTubeB s ⟨h12, hs.2⟩) hsome 0
    · rw [ite_eq_right h12, ite_eq_right h12]; exact ⟨le_rfl, le_rfl⟩
  have htubeΦ : ∀ s ∈ Icc 0 R.sv, s ≤ (sHi : ℝ) / 2 ^ 60 →
      (if (1 / 2 : ℝ) ≤ s then tubeLo B 1 s else (R.x s).Φ) ≤ (R.x s).Φ ∧
      (R.x s).Φ ≤ (if (1 / 2 : ℝ) ≤ s then tubeHi B 1 s else (R.x s).Φ) := by
    intro s hs hsE
    by_cases h12 : (1 / 2 : ℝ) ≤ s
    · rw [ite_eq_left h12, ite_eq_left h12]
      obtain ⟨hsome, -, -⟩ := supHi_infLo_sound B 0 (ONE / 2) sHi hBcov s (hmemB s h12 hsE)
      exact tube_bounds_of_InTube B (xB R) s (hTubeB s ⟨h12, hs.2⟩) hsome 1
    · rw [ite_eq_right h12, ite_eq_right h12]; exact ⟨le_rfl, le_rfl⟩
  have htuber : ∀ s ∈ Icc (1 / 2 : ℝ) R.sv, s ≤ (sHi : ℝ) / 2 ^ 60 →
      tubeLo B 2 s ≤ (R.x s).V / (R.x s).Θ ∧ (R.x s).V / (R.x s).Θ ≤ tubeHi B 2 s := by
    intro s hs hsE
    obtain ⟨hsome, -, -⟩ := supHi_infLo_sound B 0 (ONE / 2) sHi hBcov s (hmemB s hs.1 hsE)
    exact tube_bounds_of_InTube B (xB R) s (hTubeB s hs) hsome 2
  have hlo : ∀ s ∈ Icc (1 : ℝ) ((sLo : ℝ) / 2 ^ 60),
      (if (1 / 2 : ℝ) ≤ s then tubeHi B 0 s else (R.x s).C) * ((ThiM : ℝ) / 2 ^ 60) < 1 := by
    intro s hs
    have h12 : (1 / 2 : ℝ) ≤ s := by linarith only [hs.1]
    rw [ite_eq_left h12]
    have hmem : FixedInterval.mem s ⟨ONE, sLo⟩ := by
      change ((ONE : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sLo : ℤ) : ℝ)
      rw [hONE]
      exact ⟨by have := mul_le_mul_of_nonneg_right hs.1 h2pos.le; linarith only [this],
        (le_div_iff₀ h2pos).1 hs.2⟩
    obtain ⟨-, hsup', -⟩ := supHi_infLo_sound B 0 ONE sLo hcov1 s hmem
    have h1 := hsup' hC e1
    calc tubeHi B 0 s * ((ThiM : ℝ) / 2 ^ 60) ≤ (hC : ℝ) / 2 ^ 60 * ((ThiM : ℝ) / 2 ^ 60) :=
          mul_le_mul_of_nonneg_right h1 hThi_pos.le
      _ = (hC : ℝ) * (ThiM : ℝ) / (2 ^ 60 * 2 ^ 60) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; exact hsubR
  have hhi : (1 : ℝ) ≤ (if (1 / 2 : ℝ) ≤ (sHi : ℝ) / 2 ^ 60 then tubeLo B 0 ((sHi : ℝ) / 2 ^ 60)
      else (R.x ((sHi : ℝ) / 2 ^ 60)).C) := by
    have h12 : (1 / 2 : ℝ) ≤ (sHi : ℝ) / 2 ^ 60 := by linarith only [h1sLo, hsLosHi']
    rw [ite_eq_left h12]
    obtain ⟨-, -, hinf'⟩ := supHi_infLo_sound B 0 sHi sHi hcov2 _ (FixedInterval.mem_exact sHi)
    have h1 := hinf' lC e2
    have h2 : (1 : ℝ) ≤ (lC : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ h2pos, one_mul]; exact le_of_mul_le_mul_right hsupR h2pos
    exact h2.trans h1
  have hwin_s : (1.90026 : ℝ) ≤ (sLo : ℝ) / 2 ^ 60 ∧ (sHi : ℝ) / 2 ^ 60 ≤ 1.90748 := by
    constructor
    · rw [le_div_iff₀ h2pos]; exact hc1.2.trans hsLo1R
    · rw [div_le_iff₀ h2pos]; exact hsHi1R.trans hc2.1
  have hwin_σ : ∀ s ∈ Icc ((sLo : ℝ) / 2 ^ 60) ((sHi : ℝ) / 2 ^ 60),
      (1.40024 : ℝ) ≤ (if (1 / 2 : ℝ) ≤ s then tubeLo B 1 s else (R.x s).Φ) ∧
      (if (1 / 2 : ℝ) ≤ s then tubeHi B 1 s else (R.x s).Φ) * ((ThiM : ℝ) / 2 ^ 60) ≤ 1.40752 := by
    intro s hs
    have h12 : (1 / 2 : ℝ) ≤ s := by linarith only [hs.1, h1sLo]
    rw [ite_eq_left h12, ite_eq_left h12]
    have hmem : FixedInterval.mem s ⟨sLo, sHi⟩ := by
      change ((sLo : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
      exact ⟨(div_le_iff₀ h2pos).1 hs.1, (le_div_iff₀ h2pos).1 hs.2⟩
    obtain ⟨-, hsup', hinf'⟩ := supHi_infLo_sound B 1 sLo sHi hcov3 s hmem
    have h1 := (div_le_iff₀ h2pos).1 (hinf' lΦ e3)
    have h2 := hsup' hΦ e4
    constructor
    · have : (1.40024 : ℝ) * 2 ^ 60 ≤ tubeLo B 1 s * 2 ^ 60 := (hc3.2.trans hΦ1R).trans h1
      exact le_of_mul_le_mul_right this h2pos
    · calc tubeHi B 1 s * ((ThiM : ℝ) / 2 ^ 60) ≤ (hΦ : ℝ) / 2 ^ 60 * ((ThiM : ℝ) / 2 ^ 60) :=
            mul_le_mul_of_nonneg_right h2 hThi_pos.le
        _ = (hΦ : ℝ) * (ThiM : ℝ) / (2 ^ 60 * 2 ^ 60) := by ring
        _ ≤ 1.40752 := by
          rw [div_le_iff₀ (by positivity)]
          have : (((FixedInterval.const 1.40752).lo : ℤ) : ℝ) * 2 ^ 60 ≤
              1.40752 * 2 ^ 60 * 2 ^ 60 :=
            mul_le_mul_of_nonneg_right hc4.1 h2pos.le
          linarith only [this, hΦ2R]
  have hwin_r : ∀ s ∈ Icc ((sLo : ℝ) / 2 ^ 60) ((sHi : ℝ) / 2 ^ 60),
      (0.29240 : ℝ) ≤ tubeLo B 2 s ∧ tubeHi B 2 s ≤ 0.29652 := by
    intro s hs
    have hmem : FixedInterval.mem s ⟨sLo, sHi⟩ := by
      change ((sLo : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
      exact ⟨(div_le_iff₀ h2pos).1 hs.1, (le_div_iff₀ h2pos).1 hs.2⟩
    obtain ⟨-, hsup', hinf'⟩ := supHi_infLo_sound B 2 sLo sHi hcov3 s hmem
    have h1 := (div_le_iff₀ h2pos).1 (hinf' lr e5)
    have h2 := (le_div_iff₀ h2pos).1 (hsup' hr e6)
    constructor
    · have : (0.29240 : ℝ) * 2 ^ 60 ≤ tubeLo B 2 s * 2 ^ 60 := (hc5.2.trans hr1R).trans h1
      exact le_of_mul_le_mul_right this h2pos
    · have : tubeHi B 2 s * 2 ^ 60 ≤ (0.29652 : ℝ) * 2 ^ 60 := (h2.trans hr2R).trans hc6.1
      exact le_of_mul_le_mul_right this h2pos
  have hW6' : ∀ s ∈ Icc (1 / 2 : ℝ) ((sHi : ℝ) / 2 ^ 60), tubeHi B 2 s ≤ 0.32 := by
    intro s hs
    obtain ⟨-, hsup', -⟩ := supHi_infLo_sound B 2 (ONE / 2) sHi hBcov s (hmemB s hs.1 hs.2)
    have h2 := (le_div_iff₀ h2pos).1 (hsup' hr6 e7)
    have : tubeHi B 2 s * 2 ^ 60 ≤ (0.32 : ℝ) * 2 ^ 60 := (h2.trans hW6R).trans hc7.1
    exact le_of_mul_le_mul_right this h2pos
  exact crossing_W6_of_tube ⟨hIB, hΘ₀⟩ R
    (fun s ↦ if (1 / 2 : ℝ) ≤ s then tubeLo B 0 s else (R.x s).C)
    (fun s ↦ if (1 / 2 : ℝ) ≤ s then tubeHi B 0 s else (R.x s).C)
    (fun s ↦ if (1 / 2 : ℝ) ≤ s then tubeLo B 1 s else (R.x s).Φ)
    (fun s ↦ if (1 / 2 : ℝ) ≤ s then tubeHi B 1 s else (R.x s).Φ)
    (tubeLo B 2) (tubeHi B 2) ((sLo : ℝ) / 2 ^ 60) ((sHi : ℝ) / 2 ^ 60) ((sHi : ℝ) / 2 ^ 60)
    ((ThiM : ℝ) / 2 ^ 60) hT htubeC htubeΦ htuber hlo hhi hsLosHi' le_rfl hwin_s
      hwin_σ hwin_r hW6'

/-- The crossing state from a pre-crossing certificate, under the hypotheses of `pre_rows_of_cert₂`:
`s_v ∈ [sLo, sHi]`, `1 < s_v`, `C(s_v) = ψ₀ / tan ψ₀`, `Φ(s_v)` and `r(s_v)` between the bounds
`infLo` and `supHi` read off phase B on `[sLo, sHi]`, and `Θ(s_v)`, `V(s_v)` positive. -/
theorem pre_tight_of_cert₂ (tab : List HCell) (hs : TableSound tab)
    (A B : List PieceCert) (P : Array FixedInterval)
    (initA initB : Array FixedInterval) (Clo Chi0 sLo sHi : ℤ)
    (hP : P = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩])
    (hinitA : initA = #[⟨Clo, Chi0⟩, ⟨0, 0⟩])
    (hA : chainOK (preFieldA tab) initA A = true)
    (hApcs : ∀ pc ∈ A, checkPiece (preFieldA tab) P pc = true)
    (hB : chainOK (preFieldB tab) initB B = true)
    (hBpcs : ∀ pc ∈ B, checkPiece (preFieldB tab) P pc = true)
    (hinitB : initBOK A initB = true)
    (hrows : preRowsOK A B sLo sHi ThiM = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (hsb : (Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (Chi0 : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    (lΦ hΦ lr hr : ℤ) (hlΦ : infLo B 1 sLo sHi = some lΦ) (hhΦ : supHi B 1 sLo sHi = some hΦ)
    (hlr : infLo B 2 sLo sHi = some lr) (hhr : supHi B 2 sLo sHi = some hr) :
    (sLo : ℝ) / 2 ^ 60 ≤ R.sv ∧ R.sv ≤ (sHi : ℝ) / 2 ^ 60 ∧ 1 < R.sv ∧
    (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
    (lΦ : ℝ) / 2 ^ 60 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ (hΦ : ℝ) / 2 ^ 60 ∧
    (lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧ (R.x R.sv).V / (R.x R.sv).Θ ≤
      (hr : ℝ) / 2 ^ 60 ∧
    0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  obtain ⟨hc0, -⟩ := hIB.c₀_mem
  subst hP hinitA
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hhalf : ((ONE / 2 : ℤ) : ℝ) = 1 / 2 * 2 ^ 60 := by norm_num [ONE]
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hrows' := hrows
  simp only [preRowsOK, Bool.and_eq_true, decide_eq_true_eq] at hrows'
  obtain ⟨⟨⟨⟨⟨hAhead, hAcov⟩, hBhead⟩, hBcov⟩, hONEsLo, hsLosHi⟩, hmatch⟩ := hrows'
  split at hmatch
  swap
  · exact absurd hmatch Bool.false_ne_true
  rename_i hC lC _ _ lr' _ _ e1 e2 _ _ e5 _ _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨hsub, hsup⟩, -, -⟩, -, -⟩, hr1, -⟩, -⟩ := hmatch
  have elr : lr' = lr := Option.some.inj (e5.symm.trans hlr)
  rw [elr] at hr1
  have hinitB' := hinitB
  simp only [initBOK, Bool.and_eq_true, decide_eq_true_eq] at hinitB'
  obtain ⟨-, hmatchB⟩ := hinitB'
  split at hmatchB
  swap
  · exact absurd hmatchB Bool.false_ne_true
  rename_i lC0 hC0 lΦ0 hΦ0 f1 f2 f3 f4
  simp only [decide_eq_true_eq] at hmatchB
  obtain ⟨hiC1, hiC2, hiΦ1, hiΦ2, hir1, hir2⟩ := hmatchB
  have hsubR : (hC : ℝ) * (ThiM : ℝ) < 2 ^ 60 * 2 ^ 60 := by
    have h := (Int.cast_lt (R := ℝ)).2 hsub
    push_cast at h; rw [hONE] at h; exact h
  have hsupR : (2 : ℝ) ^ 60 * 2 ^ 60 ≤ (lC : ℝ) * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hsup
    push_cast at h; rw [hONE] at h; exact h
  have hr1R : (((FixedInterval.const 0.29240).hi : ℤ) : ℝ) ≤ (lr : ℝ) := by exact_mod_cast hr1
  have hONEsLoR : (2 : ℝ) ^ 60 ≤ (sLo : ℝ) := by rw [← hONE]; exact_mod_cast hONEsLo
  have hsLosHiR : (sLo : ℝ) ≤ (sHi : ℝ) := by exact_mod_cast hsLosHi
  have hc5 := pre_rows_of_cert_const_aux 0.29240
  have hc8 := pre_rows_of_cert_const_aux 0.0732
  have hc9 := pre_rows_of_cert_const_aux (1 / 10000)
  have hcT := pre_rows_of_cert_const_aux (1 + 1 / 30000 + 14 / 10000000000)
  have hq5 : ((0.29240 : ℚ) : ℝ) = (0.29240 : ℝ) := by norm_num
  have hq8 : ((0.0732 : ℚ) : ℝ) = (0.0732 : ℝ) := by norm_num
  have hq9 : ((1 / 10000 : ℚ) : ℝ) = (1 / 10000 : ℝ) := by norm_num
  have hqT : ((1 + 1 / 30000 + 14 / 10000000000 : ℚ) : ℝ) =
      (1 + 1 / 30000 + 14 / 10000000000 : ℝ) := by
    norm_num
  rw [hq5] at hc5; rw [hq8] at hc8; rw [hq9] at hc9; rw [hqT] at hcT
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hψsq0 : 0 < ψ₀ ^ 2 := by positivity
  have hpOKB : (preSemB tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hpOKA : (preSemA tab hs).pOK (fun _ ↦ ψ₀ ^ 2) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000
    exact ⟨hψsq0, hψsq⟩
  have hPmem : ∀ k : Fin 1, FixedInterval.mem ((fun _ : Fin 1 ↦ ψ₀ ^ 2) k)
      ((#[⟨0, (FixedInterval.const (1 / 10000)).hi⟩] : Array FixedInterval).getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    change (((0 : ℤ) : ℤ) : ℝ) ≤ ψ₀ ^ 2 * 2 ^ 60 ∧
        ψ₀ ^ 2 * 2 ^ 60 ≤ (((FixedInterval.const (1 / 10000)).hi : ℤ) : ℝ)
    refine ⟨by push_cast; positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_right hψsq h2pos.le).trans hc9.2
  have hThi_ge : (1 : ℝ) + 1 / 30000 + 14 / 10000000000 ≤ (ThiM : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ h2pos]; unfold ThiM; exact hcT.2
  have hT : tan ψ₀ / ψ₀ ≤ (ThiM : ℝ) / 2 ^ 60 := by
    have ht := (tan_ratio_bounds hψ hψ1).2
    have h4 : ψ₀ ^ 4 ≤ 1 / 100000000 := by
      have := mul_le_mul hψsq hψsq (sq_nonneg ψ₀) (by norm_num)
      rw [show ψ₀ ^ 4 = ψ₀ ^ 2 * ψ₀ ^ 2 by ring]; linarith only [this]
    linarith only [ht, h4, hψsq, hThi_ge]
  have hThi_pos : 0 < (ThiM : ℝ) / 2 ^ 60 := by linarith only [hThi_ge]
  obtain ⟨hxcA, hxdA⟩ := preRun_solvesA tab hs ⟨hIB, hΘ₀⟩ R
  have hs0A : ∀ pc, A.head? = some pc → (0 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc; rw [pre_rows_of_cert_head_aux hAhead pc hpc]; simp
  have hCzero : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΦzero : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hinitA' : ∀ i : Fin 2,
      FixedInterval.mem (xA R i 0)
        ((#[⟨Clo, Chi0⟩, ⟨0, 0⟩] : Array FixedInterval).getD i.val ⟨0, 0⟩) := by
    intro i
    fin_cases i
    · change (((Clo : ℤ) : ℤ) : ℝ) ≤ (R.x 0).C * 2 ^ 60 ∧ (R.x 0).C * 2 ^ 60 ≤ ((Chi0 : ℤ) : ℝ)
      rw [hCzero]
      exact ⟨(div_le_iff₀ h2pos).1 hsb.1, (le_div_iff₀ h2pos).1 hsb.2⟩
    · change (((0 : ℤ) : ℤ) : ℝ) ≤ (R.x 0).Φ * 2 ^ 60 ∧ (R.x 0).Φ * 2 ^ 60 ≤ (((0 : ℤ) : ℤ) : ℝ)
      rw [hΦzero]; simp
  have hTubeA := chainOK_sound (preFieldA tab) (preSemA tab hs) _ _ A hA hApcs
      (fun _ ↦ ψ₀ ^ 2) hpOKA hPmem
    0 hs0A R.sv (xA R) hxcA hxdA hinitA'
  obtain ⟨hhalf_sv, -, hr0, hr01, -, -⟩ := preRun_half ⟨hIB, hΘ₀⟩ R
  have hmemHalf : FixedInterval.mem (1 / 2 : ℝ) ⟨ONE / 2, ONE / 2⟩ := by
    change ((ONE / 2 : ℤ) : ℝ) ≤ 1 / 2 * 2 ^ 60 ∧ 1 / 2 * 2 ^ 60 ≤ ((ONE / 2 : ℤ) : ℝ)
    rw [hhalf]; exact ⟨le_rfl, le_rfl⟩
  have h0half : (0 : ℤ) ≤ ONE / 2 := by norm_num [ONE]
  have hAcov' : covers A (ONE / 2) (ONE / 2) = true :=
    pre_rows_of_cert_covers_mono_aux h0half le_rfl hAcov
  have hInA : InTube 2 A (xA R) (1 / 2) := hTubeA (1 / 2) ⟨by norm_num, hhalf_sv⟩
  obtain ⟨hsomeA, hsupA0, hinfA0⟩ :=
    supHi_infLo_sound A 0 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  obtain ⟨-, hsupA1, hinfA1⟩ := supHi_infLo_sound A 1 (ONE / 2) (ONE / 2) hAcov' (1 / 2) hmemHalf
  have hbC : tubeLo A 0 (1 / 2) ≤ (R.x (1 / 2)).C ∧ (R.x (1 / 2)).C ≤ tubeHi A 0 (1 / 2) :=
    tube_bounds_of_InTube A (xA R) (1 / 2) hInA hsomeA 0
  have hbΦ : tubeLo A 1 (1 / 2) ≤ (R.x (1 / 2)).Φ ∧ (R.x (1 / 2)).Φ ≤ tubeHi A 1 (1 / 2) :=
    tube_bounds_of_InTube A (xA R) (1 / 2) hInA hsomeA 1
  have hinitB' : ∀ i : Fin 3, FixedInterval.mem (xB R i (1 / 2)) (initB.getD i.val ⟨0, 0⟩) := by
    intro i
    fin_cases i
    · change (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).C * 2 ^ 60 ∧
        (R.x (1 / 2)).C * 2 ^ 60 ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h1 := (div_le_iff₀ h2pos).1 (hinfA0 lC0 f1)
      have h2 := (le_div_iff₀ h2pos).1 (hsupA0 hC0 f2)
      have h3 : (((initB.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lC0 : ℝ) := by exact_mod_cast hiC1
      have h4 : (hC0 : ℝ) ≤ (((initB.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiC2
      have m1 := mul_le_mul_of_nonneg_right hbC.1 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hbC.2 h2pos.le
      exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
    · change (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).Φ * 2 ^ 60 ∧
        (R.x (1 / 2)).Φ * 2 ^ 60 ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h1 := (div_le_iff₀ h2pos).1 (hinfA1 lΦ0 f3)
      have h2 := (le_div_iff₀ h2pos).1 (hsupA1 hΦ0 f4)
      have h3 : (((initB.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lΦ0 : ℝ) := by exact_mod_cast hiΦ1
      have h4 : (hΦ0 : ℝ) ≤ (((initB.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hiΦ2
      have m1 := mul_le_mul_of_nonneg_right hbΦ.1 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hbΦ.2 h2pos.le
      exact ⟨(h3.trans h1).trans m1, (m2.trans h2).trans h4⟩
    · change (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ∧
        (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 ≤ (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ)
      have h3 : (((initB.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast hir1
      have h4 : (((FixedInterval.const 0.0732).hi : ℤ) : ℝ) ≤
          (((initB.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
        exact_mod_cast hir2
      have m1 : 0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ * 2 ^ 60 := mul_nonneg hr0 h2pos.le
      have m2 := mul_le_mul_of_nonneg_right hr01 h2pos.le
      push_cast at h3
      exact ⟨h3.trans m1, (m2.trans hc8.2).trans h4⟩
  obtain ⟨hxcB, hxdB⟩ := preRun_solvesB tab hs ⟨hIB, hΘ₀⟩ R
  have hs0B : ∀ pc, B.head? = some pc → (1 / 2 : ℝ) = ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 := by
    intro pc hpc
    rw [pre_rows_of_cert_head_aux hBhead pc hpc, hhalf, mul_div_assoc, div_self h2pos.ne', mul_one]
  have hTubeB := chainOK_sound (preFieldB tab) (preSemB tab hs) _ initB B hB hBpcs
      (fun _ ↦ ψ₀ ^ 2) hpOKB
    hPmem (1 / 2) hs0B R.sv (xB R) (fun i ↦ (hxcB i).mono (Icc_subset_Icc_left (by norm_num)))
    (fun i u hu ↦ hxdB i u ⟨lt_trans (by norm_num) hu.1, hu.2⟩) hinitB'
  have hhalfONE : ONE / 2 ≤ ONE := by norm_num [ONE]
  have hcov1 : covers B ONE sLo = true := pre_rows_of_cert_covers_mono_aux hhalfONE hsLosHi hBcov
  have hcov2 : covers B sHi sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans (hONEsLo.trans hsLosHi)) le_rfl hBcov
  have hcov3 : covers B sLo sHi = true :=
    pre_rows_of_cert_covers_mono_aux (hhalfONE.trans hONEsLo) le_rfl hBcov
  have hmemB : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ (sHi : ℝ) / 2 ^ 60 →
      FixedInterval.mem s ⟨ONE / 2, sHi⟩ := by
    intro s h1 h2
    change ((ONE / 2 : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    rw [hhalf]
    exact ⟨mul_le_mul_of_nonneg_right h1 h2pos.le, (le_div_iff₀ h2pos).1 h2⟩
  have h1sLo : (1 : ℝ) ≤ (sLo : ℝ) / 2 ^ 60 := by rw [le_div_iff₀ h2pos, one_mul]; exact hONEsLoR
  have hsLosHi' : (sLo : ℝ) / 2 ^ 60 ≤ (sHi : ℝ) / 2 ^ 60 :=
    (div_le_div_iff_of_pos_right h2pos).2 hsLosHiR
  obtain ⟨h1sv, -, hCsv, -⟩ := preRun_crossing_facts ⟨hIB, hΘ₀⟩ R
  obtain ⟨-, -, -, -, -, -, -, -, -, hΘpos, -, -, hCge, -⟩ := preRun_components ⟨hIB, hΘ₀⟩ R
  have hlo' : (sLo : ℝ) / 2 ^ 60 < R.sv := by
    refine sv_gt_of_subcritical ⟨hIB, hΘ₀⟩ R (fun s hs hsv ↦ ?_)
    have h12 : (1 / 2 : ℝ) ≤ s := by linarith only [hs.1]
    have hs0 : (0 : ℝ) ≤ s := by linarith only [hs.1]
    have hsE : s ≤ (sHi : ℝ) / 2 ^ 60 := hs.2.trans hsLosHi'
    obtain ⟨hsome, -, -⟩ := supHi_infLo_sound B 0 (ONE / 2) sHi hBcov s (hmemB s h12 hsE)
    have hbC : tubeLo B 0 s ≤ (R.x s).C ∧ (R.x s).C ≤ tubeHi B 0 s :=
      tube_bounds_of_InTube B (xB R) s (hTubeB s ⟨h12, hsv⟩) hsome 0
    have hmem : FixedInterval.mem s ⟨ONE, sLo⟩ := by
      change ((ONE : ℤ) : ℝ) ≤ s * 2 ^ 60 ∧ s * 2 ^ 60 ≤ ((sLo : ℤ) : ℝ)
      rw [hONE]
      exact ⟨by have := mul_le_mul_of_nonneg_right hs.1 h2pos.le; linarith only [this],
        (le_div_iff₀ h2pos).1 hs.2⟩
    obtain ⟨-, hsup', -⟩ := supHi_infLo_sound B 0 ONE sLo hcov1 s hmem
    have h1 := hsup' hC e1
    have hCnn : 0 ≤ (R.x s).C := (mul_nonneg hψ.le hc0).trans (hCge s ⟨hs0, hsv⟩)
    calc (R.x s).C * (tan ψ₀ / ψ₀) ≤ (R.x s).C * ((ThiM : ℝ) / 2 ^ 60) :=
          mul_le_mul_of_nonneg_left hT hCnn
      _ ≤ tubeHi B 0 s * ((ThiM : ℝ) / 2 ^ 60) := mul_le_mul_of_nonneg_right hbC.2 hThi_pos.le
      _ ≤ (hC : ℝ) / 2 ^ 60 * ((ThiM : ℝ) / 2 ^ 60) := mul_le_mul_of_nonneg_right h1 hThi_pos.le
      _ = (hC : ℝ) * (ThiM : ℝ) / (2 ^ 60 * 2 ^ 60) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; exact hsubR
  have hhi' : R.sv ≤ (sHi : ℝ) / 2 ^ 60 := by
    have h12 : (1 / 2 : ℝ) ≤ (sHi : ℝ) / 2 ^ 60 := by linarith only [h1sLo, hsLosHi']
    refine sv_le_of_one_le_C ⟨hIB, hΘ₀⟩ R (h1sLo.trans hsLosHi') (fun hlt ↦ ?_)
    obtain ⟨hsome, -, hinf'⟩ := supHi_infLo_sound B 0 sHi sHi hcov2 _ (FixedInterval.mem_exact sHi)
    have hbC : tubeLo B 0 ((sHi : ℝ) / 2 ^ 60) ≤ (R.x ((sHi : ℝ) / 2 ^ 60)).C ∧
        (R.x ((sHi : ℝ) / 2 ^ 60)).C ≤ tubeHi B 0 ((sHi : ℝ) / 2 ^ 60) :=
      tube_bounds_of_InTube B (xB R) _ (hTubeB _ ⟨h12, hlt.le⟩) hsome 0
    have h1 := hinf' lC e2
    have h2 : (1 : ℝ) ≤ (lC : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ h2pos, one_mul]; exact le_of_mul_le_mul_right hsupR h2pos
    exact (h2.trans h1).trans hbC.1
  have h12sv : (1 / 2 : ℝ) ≤ R.sv := by linarith only [h1sv]
  have hInB := hTubeB R.sv ⟨h12sv, le_rfl⟩
  have hmemsv : FixedInterval.mem R.sv ⟨sLo, sHi⟩ := by
    change ((sLo : ℤ) : ℝ) ≤ R.sv * 2 ^ 60 ∧ R.sv * 2 ^ 60 ≤ ((sHi : ℤ) : ℝ)
    exact ⟨(div_le_iff₀ h2pos).1 hlo'.le, (le_div_iff₀ h2pos).1 hhi'⟩
  obtain ⟨hsome1, hsup1, hinf1⟩ := supHi_infLo_sound B 1 sLo sHi hcov3 R.sv hmemsv
  obtain ⟨-, hsup2, hinf2⟩ := supHi_infLo_sound B 2 sLo sHi hcov3 R.sv hmemsv
  have hbΦ : tubeLo B 1 R.sv ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ tubeHi B 1 R.sv :=
    tube_bounds_of_InTube B (xB R) R.sv hInB hsome1 1
  have hbr : tubeLo B 2 R.sv ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧
      (R.x R.sv).V / (R.x R.sv).Θ ≤ tubeHi B 2 R.sv :=
    tube_bounds_of_InTube B (xB R) R.sv hInB hsome1 2
  have hΘsv : 0 < (R.x R.sv).Θ := hΘpos R.sv ⟨R.sv_pos.le, le_rfl⟩
  have hrlo : (lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ := (hinf2 lr hlr).trans hbr.1
  have hrpos : 0 < (R.x R.sv).V / (R.x R.sv).Θ := by
    have hlrpos : (0 : ℝ) < (lr : ℝ) / 2 ^ 60 := by
      rw [lt_div_iff₀ h2pos, zero_mul]
      have : (0 : ℝ) < 0.29240 * 2 ^ 60 := by positivity
      linarith only [this, hc5.2, hr1R]
    exact hlrpos.trans_le hrlo
  refine ⟨hlo'.le, hhi', h1sv, hCsv, (hinf1 lΦ hlΦ).trans hbΦ.1, hbΦ.2.trans (hsup1 hΦ hhΦ), hrlo,
    hbr.2.trans (hsup2 hr hhr), hΘsv, ?_⟩
  have hV := mul_pos hrpos hΘsv
  rwa [div_mul_cancel₀ _ hΘsv.ne'] at hV

end BoussinesqBlowup.Num
