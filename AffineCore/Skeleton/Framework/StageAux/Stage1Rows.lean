/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.Stage1CoreLanding
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerExtras

public import AffineCore.Skeleton.Framework.StageAux.Stage1Rows.Landing

/-!
# The core of Lemma 4.11 applied to the first steer

For every kick in `[0, lamMax]`, `member_log_gain` writes the log of `Pamp` along the steer run as
the integral of the coefficients, and `firstStage_family_logGain` bounds the log gain of the family
readout over the steer. The steer runs of the first stage satisfy the hypotheses of the core of
Lemma 4.11 from `Stage1CoreLanding` (`core_family_hyps`, `core_applied`), so the normalised slope
at `tb` is continuous and strictly decreasing in the kick (`v_tB_core`). Proposition 4.12 (b), (e),
Lemma 4.10 and the landing clauses of Lemma 4.11 for the first stage are in
`AffineCore.Skeleton.Framework.StageAux.Stage1Rows.Landing`.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Rows
open Protocol Protocol.StageSetup Stage1Run

/-- The dip of the first steer starts before `tb`: `t1 + 1/(sigma0 sin s*) < tb`. -/
private theorem t1_add_one_div_lt_tb (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th + 1 / (P.sigma0 * Real.sin P.sStar) <
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
  obtain ⟨hsin, hσ0, -⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  rw [tb0_eq W P N1 k, add_div]
  have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by positivity
  linarith

/-- For every kick in `[0, lamMax]`, the log of `Pamp` along the steer run is given by the integral
of the coefficients and is bounded. -/
private theorem member_log_gain (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible)
    (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (l : ℝ) (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax)
    (hbox : ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      IntervalIntegrable (fun s ↦
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l s).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l s).Theta 0)) volume
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) t ∧
      Real.log (-((Readout.stageSetup (protocolData W.CS P N1 k) 0).family
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l t).Theta 0 /
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) =
        ∫ s in ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)..t,
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l s).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l s).Theta 0) ∧
      0 ≤
        Real.log (-((Readout.stageSetup (protocolData W.CS P N1 k) 0).family
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l t).Theta 0 /
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) ∧
      Real.log (-((Readout.stageSetup (protocolData W.CS P N1 k) 0).family
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l t).Theta 0 /
        -((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)).Theta 0) ≤ 1 + 1 / P.Lambda1 := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC l hl hbox
  have hnegall := member_Theta_neg W hW P hP hComp N1 hN1 k D hC l hl hbox
  have hK := dip_small_le W hW P hP hComp N1 k
  have hΛ' : (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam = P.Lambda1 :=
    inp0_Lam W P N1 k
  set S := Readout.stageSetup (protocolData W.CS P N1 k) 0
  set pr := (protocolData W.CS P N1 k).pr
  set th := (protocolData W.CS P N1 k).th
  set F := S.family pr th l
  set t1 := S.t1 pr th
  set tb := S.tb pr th
  set w := fun s ↦ S.P.A0 * Real.sin P.sStar / S.P.Nlay 0 * (F s).Omega 0 / (F s).Theta 0
  have hc : t1 + 1 / (P.sigma0 * Real.sin P.sStar) < tb := t1_add_one_div_lt_tb W P hP N1 k
  have first := Rr.first_record
  rw [min_eq_right hc.le] at first
  obtain ⟨htdm, -⟩ := Rr.td_facts hc
  rw [min_eq_right hc.le] at htdm
  have hfw := Rr.first_windows
  rw [min_eq_right hc.le] at hfw
  obtain ⟨hdip, -, h2abs, -⟩ := Rr.dip_record hc
  have hchi := Rr.dip_chi_window hc (dip_small W hW P hP hComp N1 k)
  set td := t1 + 1 / (P.sigma0 * Real.sin P.sStar)
  have htd1 : t1 ≤ td := le_add_of_nonneg_right (by positivity)
  have hδ : td + (tb - td) = tb := by ring
  have hwcont := Stage1Dip.w_cont hdip
    (by rw [hδ]; exact fun t ht ↦ hnegall t ⟨htd1.trans ht.1, ht.2⟩)
  rw [hδ] at hwcont
  have hΘ1 : (F t1).Theta 0 < 0 := Rr.Theta_init
  have hΘd : (F td).Theta 0 < 0 := hnegall _ ⟨htd1, hc.le⟩
  have hwfirst := first.continuousOn_w
  have hlog1 : ∀ t ∈ Icc t1 td,
      Real.log ((F t).Theta 0 / (F t1).Theta 0) = ∫ s in t1..t, w s := by
    intro t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (first.continuousOn_logGain.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ (first.hasDerivAt_logGain ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      ((hwfirst.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)]
    simp only [div_self hΘ1.ne, Real.log_one, sub_zero]
  have hlog2 : ∀ t ∈ Icc td tb,
      Real.log ((F t).Theta 0 / (F td).Theta 0) = ∫ s in td..t, w s := by
    intro t ht
    have hcontlog : ContinuousOn (fun s ↦ Real.log ((F s).Theta 0 / (F td).Theta 0)) (Icc td t) :=
      ((hdip.Θ_cont.mono (by rw [hδ]; exact Icc_subset_Icc le_rfl ht.2)).div_const _).log
        (fun s hs ↦ (div_pos_of_neg_of_neg (hnegall s ⟨htd1.trans hs.1, hs.2.trans ht.2⟩) hΘd).ne')
    have hderiv : ∀ s ∈ Ioo td t,
        HasDerivWithinAt (fun r ↦ Real.log ((F r).Theta 0 / (F td).Theta 0)) (w s) (Ioi s) s := by
      intro s hs
      have hd := ((hdip.Θ_deriv s (by rw [hδ]; exact ⟨hs.1, hs.2.trans_le ht.2⟩)).div_const
        ((F td).Theta 0)).log
        (div_pos_of_neg_of_neg (hnegall s ⟨htd1.trans hs.1.le, hs.2.le.trans ht.2⟩) hΘd).ne'
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [w]
      rw [div_div_div_cancel_right₀ hΘd.ne, mul_div_assoc]
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcontlog hderiv
      ((hwcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)]
    simp only [div_self hΘd.ne, Real.log_one, sub_zero]
  intro t ht
  have hΘt : (F t).Theta 0 < 0 := hnegall t ht
  have hPt1 : 0 < -(F t1).Theta 0 := by linarith
  have hmain : IntervalIntegrable w volume t1 t ∧
      Real.log (-(F t).Theta 0 / -(F t1).Theta 0) = ∫ s in t1..t, w s := by
    rw [neg_div_neg_eq]
    rcases le_total t td with hle | hge
    · exact ⟨(hwfirst.mono (Icc_subset_Icc le_rfl hle)).intervalIntegrable_of_Icc ht.1,
        hlog1 t ⟨ht.1, hle⟩⟩
    have hi1 : IntervalIntegrable w volume t1 td := hwfirst.intervalIntegrable_of_Icc htd1
    have hi2 : IntervalIntegrable w volume td t :=
      (hwcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc hge
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← hlog1 _ ⟨htd1, le_rfl⟩,
      ← hlog2 t ⟨hge, ht.2⟩, ← Real.log_mul (div_pos_of_neg_of_neg hΘd hΘ1).ne'
        (div_pos_of_neg_of_neg hΘt hΘd).ne']
    have key : ∀ a b c : ℝ, b ≠ 0 → c ≠ 0 → a / c = b / c * (a / b) := by grind
    exact congrArg Real.log (key _ _ _ hΘd.ne hΘ1.ne)
  refine ⟨hmain.1, hmain.2, ?_, ?_⟩
  · apply Real.log_nonneg
    rw [le_div_iff₀ hPt1, one_mul]
    rcases le_total t td with hle | hge
    · linarith [first.Theta_le t ⟨ht.1, hle⟩]
    obtain ⟨-, hlow, -⟩ := hchi t ⟨hge, ht.2⟩
    rw [hΛ'] at hlow hK
    rw [abs_of_neg hΘ1, abs_of_neg hΘd] at h2abs
    have hratio : 2 / 3 ≤ (F t).Theta 0 / (F td).Theta 0 := by linarith
    rw [le_div_iff_of_neg hΘd] at hratio
    linarith
  have hPt : 0 < -(F t).Theta 0 := by linarith
  rcases le_total t td with hle | hge
  · obtain ⟨hlo, -, -, -⟩ := hfw t ⟨ht.1, hle⟩
    have h1 : -(F t).Theta 0 / -(F t1).Theta 0 ≤ Real.exp 1 := by
      rw [div_le_iff₀ hPt1]; linarith
    calc _ ≤ Real.log (Real.exp 1) := Real.log_le_log (div_pos hPt hPt1) h1
      _ = 1 := Real.log_exp 1
      _ ≤ 1 + 1 / P.Lambda1 := by linarith [show (0 : ℝ) < 1 / P.Lambda1 from by positivity]
  obtain ⟨-, -, hup⟩ := hchi t ⟨hge, ht.2⟩
  rw [hΛ'] at hup
  have hup' : (F t).Theta 0 / (F td).Theta 0 ≤ 1 + 1 / P.Lambda1 := by
    have e : (P.sigma0 * Real.sin P.sStar) * (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) =
        1 / P.Lambda1 := by field_simp
    linarith
  obtain ⟨hdlo, -, -, -⟩ := hfw _ htdm
  have h1 : -(F t).Theta 0 ≤ (1 + 1 / P.Lambda1) * -(F td).Theta 0 := by
    rw [div_le_iff_of_neg hΘd] at hup'
    linarith
  have h3 : -(F t).Theta 0 / -(F t1).Theta 0 ≤ (1 + 1 / P.Lambda1) * Real.exp 1 := by
    rw [div_le_iff₀ hPt1, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc _ ≤ Real.log ((1 + 1 / P.Lambda1) * Real.exp 1) := Real.log_le_log (div_pos hPt hPt1) h3
    _ = Real.log (1 + 1 / P.Lambda1) + 1 := by cas
    _ ≤ 1 + 1 / P.Lambda1 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / P.Lambda1 by positivity)]

/-- For every kick, the family readout has log gain between `1` and `2 + 1/Lam` over the steer and
`Pamp ≤ e^{2 + 1/Lam} N1^{-1 + β}`. -/
theorem firstStage_family_logGain (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1),
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k 1 lam).tOne 1)
        ((Protocol.familyReadout W P N1 k 1 lam).tB 1),
        0 < (Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t ∧
        Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
          ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) =
          1 + (Protocol.familyReadout W P N1 k 1 lam).Gam P N1 k 1 *
            (∫ r in ((Protocol.familyReadout W P N1 k 1 lam).tOne 1)..t,
              StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam) r) ∧
        1 ≤ Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
          ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) ∧
        Real.log ((Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t /
          (Protocol.familyReadout W P N1 k 1 lam).Pamp 1
          ((Protocol.familyReadout W P N1 k 1 lam).tA 1)) ≤ 2 + (SkeletonReadout.Lam P N1 k 1)⁻¹ ∧
        (Protocol.familyReadout W P N1 k 1 lam).Pamp 1 t ≤
          Real.exp (2 + (SkeletonReadout.Lam P N1 k 1)⁻¹) * N P N1 1 ^ (-1 + beta) := by
  intro lam hlam
  rw [Stage1Readout.lamMax_one_eq_inputs] at hlam
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  obtain ⟨htin, hta, ht1, _⟩ := times0 W P hP N1 k D hC
  have hT := Stage1Readout.family_times W P N1 k lam
  have hGf := Stage1Readout.family_Gam_one W P N1 k lam
  have hnegall := member_Theta_neg W hW P hP hComp N1 hN1 k D hC lam hlam (hbox lam hlam)
  obtain ⟨hPa, hP1⟩ := member_blend W P hP N1 hN1 k D hC lam hlam
  have hgain := member_log_gain W hW P hP hComp N1 hN1 k D hC lam hlam (hbox lam hlam)
  have hPapos : 0 < N1 ^ (beta - 1) := Real.rpow_pos_of_pos hN1pos _
  have hv := sigma0_div_eq W P hP N1 hN1 k
  set S := Readout.stageSetup (protocolData W.CS P N1 k) 0
  set pr := (protocolData W.CS P N1 k).pr
  set th := (protocolData W.CS P N1 k).th
  set R := Protocol.familyReadout W P N1 k 1 lam
  set F := S.family pr th lam
  set ta := S.ta pr th
  set t1 := S.t1 pr th
  set tb := S.tb pr th
  have ht1eq : R.tOne 1 = t1 := by rw [hT.2.2.1]; exact Stage1Readout.tOne_one W P N1 k
  have htBeq : R.tB 1 = tb := by rw [hT.2.2.2.1]; exact Stage1Readout.tB_one W P N1 k
  have htAeq : R.tA 1 = ta := by rw [hT.2.1]; exact Stage1Readout.tA_one W P N1 k
  have hwin : ∀ s ∈ Icc ta tb,
      (Protocol.readout W P N1 k).tIn 1 ≤ s ∧ s ≤ (Protocol.readout W P N1 k).tB 1 := fun s hs ↦
    ⟨by rw [Stage1Readout.tIn_one_eq]; exact htin.le.trans hs.1,
      by rw [Stage1Readout.tB_one]; exact hs.2⟩
  have hids : ∀ s ∈ Icc ta tb, R.Theta 1 s = (F s).Theta 0 ∧ R.Omega 1 s = (F s).Omega 0 :=
    fun s hs ↦ ⟨(Stage1Readout.family_fields W P N1 k lam (hwin s hs).1 (hwin s hs).2).2.1,
      (Stage1Readout.family_fields W P N1 k lam (hwin s hs).1 (hwin s hs).2).2.2.1⟩
  have hvw : ∀ s ∈ Icc t1 tb, Real.sqrt P.A0 * (R.Omega 1 s / R.Theta 1 s) / N P N1 1 =
      S.P.A0 * Real.sin P.sStar / S.P.Nlay 0 * (F s).Omega 0 / (F s).Theta 0 /
        (P.sigma0 * Real.sin P.sStar) := by
    grind
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope SkeletonReadout.Pamp
  rw [ht1eq, htBeq, htAeq, hGf.1, hGf.2.2, Stage1Readout.Lam_one, inv_eq_one_div]
  intro t ht
  obtain ⟨-, hlog, hlo, hhi⟩ := hgain t ht
  have hΘt := hnegall t ht
  have hΘ1 := hnegall _ ⟨le_rfl, ht1⟩
  rw [(hids t ⟨hta.trans ht.1, ht.2⟩).1, (hids _ ⟨le_rfl, hta.trans ht1⟩).1, hPa]
  have hPt : 0 < -(F t).Theta 0 := by linarith
  have hI : (P.sigma0 * Real.sin P.sStar) *
      ∫ r in t1..t, Real.sqrt P.A0 * (R.Omega 1 r / R.Theta 1 r) / N P N1 1 =
      Real.log (-(F t).Theta 0 / -(F t1).Theta 0) := by
    have hcongr : ∫ r in t1..t, Real.sqrt P.A0 * (R.Omega 1 r / R.Theta 1 r) / N P N1 1 =
        ∫ r in t1..t, S.P.A0 * Real.sin P.sStar / S.P.Nlay 0 * (F r).Omega 0 / (F r).Theta 0 /
          (P.sigma0 * Real.sin P.sStar) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      exact hvw r ⟨hr.1, hr.2.trans ht.2⟩
    rw [hcongr, intervalIntegral.integral_div, ← hlog]
    field_simp
  have hsplit : Real.log (-(F t).Theta 0 / N1 ^ (beta - 1)) =
      1 + Real.log (-(F t).Theta 0 / -(F t1).Theta 0) := by
    rw [Real.log_div hPt.ne' hPapos.ne', Real.log_div hPt.ne' (by linarith : -(F t1).Theta 0 ≠ 0),
      hP1, Real.log_mul (Real.exp_pos 1).ne' hPapos.ne', Real.log_exp]
    ring
  refine ⟨hPt, by rw [hI, hsplit], by rw [hsplit]; linarith, by rw [hsplit]; linarith, ?_⟩
  have h := Real.exp_le_exp.2 (show Real.log (-(F t).Theta 0 / N1 ^ (beta - 1)) ≤
    2 + 1 / P.Lambda1 by rw [hsplit]; linarith)
  rw [Real.exp_log (div_pos hPt hPapos), div_le_iff₀ hPapos] at h
  rw [show N P N1 1 = N1 from rfl, show (-1 + beta : ℝ) = beta - 1 by ring]
  exact h

/-- The steer runs of the first stage, on the kick clock, satisfy the hypotheses of the core of
Lemma 4.11. -/
private theorem core_family_hyps (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ μ ∈ Icc 0 (P.cLam * P.Lambda1),
      ContinuousOn
        ((fun μ y ↦
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
        y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
        y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
          (P.sigma0 * Real.sin P.sStar)) μ) (Icc 0 1) ∧
        (fun μ y ↦
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
        y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
          ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
        y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) / (P.sigma0 * Real.sin P.sStar))
        μ 0 =
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
        (P.sigma0 * Real.sin P.sStar) ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt
          ((fun μ y ↦
            (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
              (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
            ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
          y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
            ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
          y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
            (P.sigma0 * Real.sin P.sStar)) μ)
          (-(μ / P.Lambda1 * P.eta2 y) -
            (fun μ y ↦
              (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
                (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
              ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
            y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
            ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
              ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
                (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
            y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
              (P.sigma0 * Real.sin P.sStar)) μ y ^ 2 / P.Lambda1) y) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, |(fun μ y ↦
          (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
            (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
            ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
          y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
            ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
          y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
          (P.sigma0 * Real.sin P.sStar)) μ y| ≤ P.cv1 := by
  obtain ⟨_, _, hA⟩ := P0_facts W P N1 k
  obtain ⟨hsin, hσ0, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hΛ' : (Readout.stageSetup (protocolData W.CS P N1 k) 0).clock.Lam = P.Lambda1 :=
    inp0_Lam W P N1 k
  have htbeq := tb0_eq W P N1 k
  have hσ2 : P.sigma0 ^ 2 = (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 := by
    rw [hA]; unfold DesignParams.sigma0; exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hK := dip_small_le W hW P hP hComp N1 k
  have hB := absw_bound_le W hW P hP hComp N1 k
  have hl₁ := lam_mem_Icc hC
  have H := regularInputs0 W P hP N1 hN1 k
  obtain ⟨htin, hta, -, -⟩ := times0 W P hP N1 k D hC
  intro μ hμ
  have hl : μ * Real.sin P.sStar ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax := by
    rw [inp0_lamMax]
    exact ⟨mul_nonneg hμ.1 hsin.le, mul_le_mul_of_nonneg_right hμ.2 hsin.le⟩
  have Rr := steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl (hbox _ hl)
  have hnegall := member_Theta_neg W hW P hP hComp N1 hN1 k D hC _ hl (hbox _ hl)
  set S := Readout.stageSetup (protocolData W.CS P N1 k) 0
  set pr := (protocolData W.CS P N1 k).pr
  set th := (protocolData W.CS P N1 k).th
  set F := S.family pr th (μ * Real.sin P.sStar)
  set t1 := S.t1 pr th
  set tb := S.tb pr th
  have hc : t1 + 1 / (P.sigma0 * Real.sin P.sStar) < tb := t1_add_one_div_lt_tb W P hP N1 k
  have hδlen : tb - (t1 + 1 / (P.sigma0 * Real.sin P.sStar)) =
      1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) := by rw [htbeq]; field_simp; ring
  obtain ⟨hdip, -, -⟩ := Rr.dip_record hc
  have habsw := Rr.dip_absw_le hc (dip_small W hW P hP hComp N1 k) (χlo := 1 / 2) (by norm_num)
    (by linarith [hK])
  have hQ := dip_Q_eq Rr
  set td := t1 + 1 / (P.sigma0 * Real.sin P.sStar)
  have htd1 : t1 ≤ td := le_add_of_nonneg_right (by positivity)
  have hδ : td + (tb - td) = tb := by ring
  have hneg : ∀ t ∈ Icc td (td + (tb - td)), (F t).Theta 0 < 0 := by
    rw [hδ]; exact fun t ht ↦ hnegall t ⟨htd1.trans ht.1, ht.2⟩
  have hwcont := Stage1Dip.w_cont hdip hneg
  have hwderiv := Stage1Dip.w_hasDerivAt hdip hneg
  rw [hδ] at hwcont hwderiv
  have hκ : 0 < P.Lambda1 * (P.sigma0 * Real.sin P.sStar) := by positivity
  have hφmem : ∀ y ∈ Icc (0 : ℝ) 1,
      td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) ∈ Icc td tb := fun y hy ↦
    ⟨le_add_of_nonneg_right (div_nonneg hy.1 hκ.le),
      by linarith [div_le_div_of_nonneg_right hy.2 hκ.le]⟩
  have hφderiv : ∀ y : ℝ,
      HasDerivAt (fun y : ℝ ↦ td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))
        (1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) y := fun y ↦ by
    simpa [one_div] using
      ((hasDerivAt_id y).div_const (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))).const_add td
  have hφcont : Continuous fun y : ℝ ↦ td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) := by
    fun_prop
  refine ⟨(hwcont.comp hφcont.continuousOn hφmem).div_const _, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hI8 := Stage1SteerExtras.family_eq_upto_td' H hΓ
      (by change 1 ≤ 1 + 1 / P.Lambda1; linarith [one_div_pos.2 hΛ])
      (l := μ * Real.sin P.sStar) (hC.family_solves _ hl₁)
    dsimp only
    rw [zero_div, add_zero, hI8 ⟨htin.le.trans (hta.trans htd1), le_rfl⟩]
  · have hty : td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) ∈ Ioo td tb :=
      ⟨lt_add_of_pos_right _ (div_pos hy.1 hκ), by linarith [div_lt_div_of_pos_right hy.2 hκ]⟩
    refine (((hwderiv _ hty).comp y (hφderiv y)).div_const
      (P.sigma0 * Real.sin P.sStar)).congr_deriv ?_
    have hQy := hQ _ ⟨hty.1.le, hty.2.le⟩
    rw [hΛ', show (S.frozenAt pr th (μ * Real.sin P.sStar)).lam = μ * Real.sin P.sStar from rfl,
      show td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) - td =
        y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) by ring,
      show P.Lambda1 * (P.sigma0 * Real.sin P.sStar) *
        (y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar))) = y by field_simp] at hQy
    have hab : S.P.A0 * Real.sin P.sStar / S.P.Nlay 0 *
        Readings.bcoef S.P (F (td + y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))) 0 =
        -(S.P.A0 * Real.sin P.sStar * (μ * Real.sin P.sStar) * P.eta2 y) := by
      have : pr.eta2 = P.eta2 := rfl
      rw [this] at hQy
      linarith
    dsimp only
    rw [hab, ← hσ2]
    simp only [F]
    field_simp
  · dsimp only
    rw [abs_div, abs_of_pos hΓ, div_le_iff₀ hΓ]
    exact (habsw _ (hφmem y hy)).trans hB

/-- For every kick, the normalised slope of the family readout at `tB` is the final value of the
core solution. -/
private theorem family_v_tB_eq (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1),
      StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1) =
      (fun μ y ↦
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) / (P.sigma0 * Real.sin P.sStar))
      (lam / Real.sin P.sStar) 1 := by
  obtain ⟨hsin, hσ0, _⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hv := sigma0_div_eq W P hP N1 hN1 k
  have htb := tb0_eq W P N1 k
  obtain ⟨htin, hta, ht1, _⟩ := times0 W P hP N1 k D hC
  intro lam _
  obtain ⟨-, hΘ, hΩ, -⟩ := Stage1Readout.family_fields W P N1 k lam
    (t := (Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
    (by rw [Stage1Readout.tIn_one_eq]; exact htin.le.trans (hta.trans ht1))
    (by rw [Stage1Readout.tB_one])
  unfold StageAnalysis.firstStageSlope SkeletonReadout.slope
  rw [(Stage1Readout.family_times W P N1 k lam).2.2.2.1, Stage1Readout.tB_one W P N1 k,
    (Stage1Readout.family_Gam_one W P N1 k lam).2.2, hΘ, hΩ]
  set S := Readout.stageSetup (protocolData W.CS P N1 k) 0
  set pr := (protocolData W.CS P N1 k).pr
  set th := (protocolData W.CS P N1 k).th
  set tb := S.tb pr th
  have hφ1 : S.t1 pr th + 1 / (P.sigma0 * Real.sin P.sStar) +
      1 / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)) = tb := by
    rw [htb]; field_simp; ring
  dsimp only
  rw [div_mul_cancel₀ lam hsin.ne', hφ1, mul_div_right_comm (Real.sqrt P.A0), hv]
  ring

/-- The conclusions of the core of Lemma 4.11 for the steer runs of the first stage. -/
private theorem core_applied (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ContinuousOn (fun μ ↦ (fun μ y ↦
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar)) μ 1) (Icc 0 (P.cLam * P.Lambda1)) ∧
    StrictAntiOn (fun μ ↦ (fun μ y ↦
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar)) μ 1) (Icc 0 (P.cLam * P.Lambda1)) ∧
    (fun μ y ↦
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) / (P.sigma0 * Real.sin P.sStar)) 0
      1 =
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar) /
      (1 +
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
        (P.sigma0 * Real.sin P.sStar) / P.Lambda1) ∧
    0 <
      (fun μ y ↦
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) /
        (P.sigma0 * Real.sin P.sStar)) 0 1 ∧
    (∀ μ ∈ Icc 0 (P.cLam * P.Lambda1),
      (fun μ y ↦
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
          (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (μ * Real.sin P.sStar)
        ((((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar)) +
      y / (P.Lambda1 * (P.sigma0 * Real.sin P.sStar)))).Theta 0) / (P.sigma0 * Real.sin P.sStar)) μ
      1 ≤
      (((Readout.stageSetup (protocolData W.CS P N1 k) 0).P.A0 * Real.sin P.sStar /
        (Readout.stageSetup (protocolData W.CS P N1 k) 0).P.Nlay 0) *
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Omega 0 /
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).lam (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        (((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) + 1 / (P.sigma0 * Real.sin P.sStar))).Theta 0) /
      (P.sigma0 * Real.sin P.sStar) - μ / P.Lambda1) := by
  obtain ⟨-, -, hΓ⟩ := rate_pos hP
  have hΛ := hP.Lambda1_pos
  have hcLam : 0 < P.cLam := by linarith [hW.vbar_gt, hComp.vbar_lt_cLam]
  have hl₁ := lam_mem_Icc hC
  obtain ⟨-, ⟨hwlo, -⟩, -⟩ :=
    (steerRun_of_conclusions W P hP hComp.sStar_le N1 hN1 k D hC _ hl₁ (hbox _ hl₁)).dip_record
      (t1_add_one_div_lt_tb W P hP N1 k)
  have hη : (∫ y in (0 : ℝ)..1, P.eta2 y) = 1 := by
    simpa only [one_mul, mul_one, sub_zero, zero_add, div_one] using
      Stage1Dip.integral_eta2_rescaled P.eta2 1 1 0 one_pos one_pos hP.eta2_support
        hP.eta2_integral
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Stage1CoreLanding.firstKickChoice_core P.Lambda1
    (P.cLam * P.Lambda1) _ P.cv1 P.eta2 _ hΛ (by positivity) (div_pos (by linarith) hΓ)
    hP.eta2_smooth.continuous.continuousOn (fun y _ ↦ hP.eta2_nonneg y) hη
    (core_family_hyps W hW P hP hComp N1 hN1 k D hC hbox)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The normalised slope at `tB` is continuous and strictly decreasing in the kick, with the core
conclusions. -/
theorem v_tB_core (W : StageWindows) (hW : W.Valid) (P : DesignParams)
    (hP : P.Admissible) (hComp : P.Compatible W) (N1 : ℝ) (hN1 : 1 ≤ N1) (k : ℕ → ℕ)
    (D : StageRunData 0)
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ContinuousOn
        (fun lam ↦ StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1))
      (Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1)) ∧
    StrictAntiOn
        (fun lam ↦ StageAnalysis.firstStageSlope P N1 (Protocol.familyReadout W P N1 k 1 lam)
      ((Protocol.familyReadout W P N1 k 1 lam).tB 1))
      (Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1)) := by
  obtain ⟨hsin, -, -⟩ := rate_pos hP
  obtain ⟨hcont, hanti, -⟩ := core_applied W hW P hP hComp N1 hN1 k D hC hbox
  have hmaps : MapsTo (fun lam : ℝ ↦ lam / Real.sin P.sStar)
      (Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k 1)) (Icc 0 (P.cLam * P.Lambda1)) := by
    intro lam hlam
    rw [Stage1Readout.lamMax_one W P N1 k] at hlam
    exact ⟨div_nonneg hlam.1 hsin.le, by rw [div_le_iff₀ hsin]; exact hlam.2⟩
  have hrec := family_v_tB_eq W P hP N1 hN1 k D hC
  refine ⟨(hcont.comp (continuousOn_id.div_const _) hmaps).congr fun lam hlam ↦ hrec lam hlam,
    fun a ha b hb hab ↦ ?_⟩
  dsimp only
  rw [hrec a ha, hrec b hb]
  exact hanti (hmaps ha) (hmaps hb) (div_lt_div_of_pos_right hab hsin)

end Stage1Rows
end StageAux
end Skeleton
end AffineCore
