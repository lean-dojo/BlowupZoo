/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.DressedDrive.Bounds

/-!
# The dressed drive of the manoeuvre

The drive of the manoeuvre up to `ts` (`chain_drive_manoeuvre`) and a cap `32/5` on the child
tilt (`chain_drive_man_cap`). Together with the drive before the manoeuvre this gives the drive of
the whole stage (`chain_drive`). The bounds along the dressed manoeuvre and
`chain_drive_man_dressed` are in `BoussinesqBlowup.StageStep.NextStage.DressedDrive.Bounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The drive of the manoeuvre up to `ts`: the dressed reduced equation and `Φ ≥ 1` after the
crossing. -/
theorem chain_drive_manoeuvre {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    ((∀ s' ∈ Icc 0 (T'.slow k ts),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
        T'.slow k ts ≤ 2.1) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u) ∧
    T'.childC k ts ≤ 7 ∧
    (∀ s ∈ Icc (T'.manStart (k + 1)) ts, 0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s)) ∧
    (∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
      |T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) - 1| ≤ 0.0014) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts, 0.991 ≤ T'.khat k u ∧ T'.khat k u ≤ 1.002) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts, T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts, -1 ≤ T'.childC k u) ∧
    (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
          (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
        (T'.zOf k) 0 (T'.slow k ts)) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) ts, (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
        1 ≤ (T'.zOf k (T'.slow k u)).Φ) := by
  obtain ⟨hκ, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, hlay, -, -, -, hψ0, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  set ms := T'.manStart (k + 1) with hms_def
  have hmsts : ms ≤ ts := hms
  have hmst1 : ms ≤ t₁ := hms.trans htst
  obtain ⟨hW, -, -⟩ := chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hwf
  have hminms : min ts ms = ms := min_eq_right hms
  obtain ⟨R₁, hR₁, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨Rc, hRc, -, -, -⟩ :=
    isKinOn_restrict T' (k + 1) t₁ ts ⟨by rw [htInk1]; exact htks, htst⟩ R₁ hR₁
  obtain ⟨hξd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts Rc hRc hwf
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) ts) :=
    fun t ht ↦ (hξd t ht).continuousWithinAt
  obtain ⟨-, hPDE, -⟩ := hrec ts ⟨htks, le_rfl⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  obtain ⟨hηd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' k hk ts Rk hRk hHk.wf
  rw [htInk] at hηd
  have hηc : ContinuousOn (T'.xiN k) (Icc (T.t k) ts) :=
    fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hηne : ∀ u ∈ Icc (T.t k) ts, T'.xiN k u ≠ 0 := by
    intro u hu hzero
    obtain ⟨hSC, -, -⟩ := hrec u hu
    have h1 := (hSC.2.2.2.2.1 u ⟨hu.1, le_rfl⟩).1
    have h2 : T'.Agrad k u = 0 := by
      unfold TowerData.Agrad TowerData.xi; rw [hzero, smul_zero, norm_zero, mul_zero]
    rw [h2, zero_div] at h1
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  set lev : ℝ → ℝ := fun u ↦ inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u) with hlev
  have hkhat_eq : ∀ u, T'.khat k u = lev u / ‖T'.xiN k u‖ := by
    intro u; unfold TowerData.khat; rw [real_inner_smul_right]; change _ = inner ℝ _ _ / _; ring
  have hperp_c : Continuous (fun v : R2 ↦ perp v) := by
    have : (fun v : R2 ↦ perp v) = fun v ↦ Jop v := by
      funext v; ext j; fin_cases j <;> simp [Jop, perp, e, EuclideanSpace.inner_single_left]
    rw [this]; exact Jop.continuous
  have hlevc : ContinuousOn lev (Icc (T.t k) ts) :=
    ContinuousOn.inner (hperp_c.comp_continuousOn hξc) hηc
  have hnc : ContinuousOn (fun u ↦ ‖T'.xiN k u‖) (Icc (T.t k) ts) := hηc.norm
  have hCc : ContinuousOn (T'.childC k) {u ∈ Icc (T.t k) ts | lev u ≠ 0} := by
    have hnum : ContinuousOn (fun u ↦
        T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) u) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
        (Icc (T.t k) ts) :=
      continuousOn_const.mul (ContinuousOn.inner hξc
        ((hnc.inv₀ (fun u hu ↦ (norm_pos_iff.2 (hηne u hu)).ne')).smul hηc))
    have hden : ContinuousOn (fun u ↦
        inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
        (Icc (T.t k) ts) :=
      ContinuousOn.inner (hperp_c.comp_continuousOn hξc)
        ((hnc.inv₀ (fun u hu ↦ (norm_pos_iff.2 (hηne u hu)).ne')).smul hηc)
    have hdenne : ∀ u ∈ {u ∈ Icc (T.t k) ts | lev u ≠ 0},
        inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) ≠ 0 := by
      intro u hu
      rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_pos_iff.2 (hηne u hu.1)).ne') hu.2
    unfold TowerData.childC
    exact (hnum.mono (fun _ ↦ And.left)).div (hden.mono (fun u hu ↦ hu.1)) hdenne
  let P : ℝ → Prop := fun U ↦ ∀ u ∈ Icc ms U, |T'.childC k u| ≤ 7 ∧ (1 / 2) * ‖T'.xiN k u‖ ≤ lev u
  have hlev_win : ∀ u ∈ Icc (T.t k) ms, 0 < lev u :=
    fun u hu ↦ (hW u (by rw [hminms]; exact hu)).2.2.2.2.1
  have hP_lev : ∀ U ∈ Icc ms ts, P U → ∀ u ∈ Icc (T.t k) U, 0 < lev u := by
    intro U hU hPU u hu
    rcases le_or_gt u ms with h | h
    · exact hlev_win u ⟨hu.1, h⟩
    · have := (hPU u ⟨h.le, hu.2⟩).2
      have hn : 0 < ‖T'.xiN k u‖ := norm_pos_iff.2 (hηne u ⟨hu.1, hu.2.trans hU.2⟩)
      linarith
  have hP_khat : ∀ U ∈ Icc ms ts, P U → ∀ u ∈ Icc ms U, 1 / 2 ≤ T'.khat k u := by
    intro U hU hPU u hu
    have hn : 0 < ‖T'.xiN k u‖ := norm_pos_iff.2 (hηne u ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩)
    rw [hkhat_eq, le_div_iff₀ hn]; linarith [(hPU u hu).2]
  have hdiffψ : ∀ x ∈ Icc (T.t k) ts, DifferentiableAt ℝ T'.ψ x := by
    intro x hx
    have htk0 : 0 < T.t k := by
      rw [← hSR.t_zero]
      exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
        (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le (hx.2.trans hts.2) with hx1 | hx1
    · rw [hx1]; exact hd1
    · have h1 : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (h1.differentiableOn (by norm_num) x ⟨htk0.le.trans hx.1, hx1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_lt_of_le htk0 hx.1) hx1)
  have hψ1 : T'.psi0 (k + 1) ≤ 1 := by
    obtain ⟨fA, ρ, hG, hfA, _, hθ⟩ :=
      TowerEstimates.TowerData.schedule_prefix T k hSR.toStateCore
    obtain ⟨hA5, -, -, -, hsmall, hnn⟩ := Schedule.steer_small_facts_aux fA ρ hG
    have hθb : 0 ≤ T.steerSched (k + 1) ∧ T.steerSched (k + 1) ≤ 0.3182 := by
      rw [← hθ (k + 1) le_rfl]
      refine ⟨hnn _, ?_⟩
      by_cases h2 : k + 1 ≤ 2
      · unfold Schedule.steerR; rw [ite_eq_left h2]
        have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
        rw [div_le_iff₀ (by positivity)]; nlinarith
      · have := hsmall k (by omega); linarith
    obtain ⟨hSCm, -, -⟩ := hrec ms ⟨ht0D.le, hms⟩
    have hA1 := (hSCm.2.2.2.2.1 ms ⟨ht0D.le, le_rfl⟩).1
    rw [le_div_iff₀ (hlay k le_rfl).1] at hA1
    have hpin := (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hmst1).1
    have hfr : (1e5 : ℝ) ≤ κ * T'.Aflat k := by
      rw [(hlay k le_rfl).2.1]; change (1e5 : ℝ) ≤ T.frakA k; rw [← hfA k le_rfl]; exact hA5 k
    have he : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
    have ham : (1 : ℝ) ≤ κ * T'.Agrad k ms := by
      have h2 := mul_le_mul_of_nonneg_left hA1 hκ.le
      have h3 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ κ * T'.Aflat k)
      nlinarith
    have hψeq : T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k ms) ^ (-(1 / 3 : ℝ)) := by
      change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
      rw [hrun.2.2.1, hpin]; rfl
    rw [hψeq]
    have hr : (κ * T'.Agrad k ms) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ham (by norm_num)
    calc T.steerSched (k + 1) * (κ * T'.Agrad k ms) ^ (-(1 / 3 : ℝ)) ≤ 0.3182 * 1 :=
          mul_le_mul hθb.2 hr (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hstep : ∀ U (hU : U ∈ Icc ms ts), P U →
      ((∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
        (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
        (T'.zOf k) 0 (T'.slow k U)) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 6.4) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, 0.991 ≤ T'.khat k u ∧ T'.khat k u ≤ 1.002) ∧
    ((∀ s' ∈ Icc 0 (T'.slow k U),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
        T'.slow k U ≤ 2.1) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, -1 ≤ T'.childC k u) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U,
      |T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) - 1| ≤ 0.0014) ∧
    (∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) U, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k U), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k U), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) U,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
        1 ≤ (T'.zOf k (T'.slow k u)).Φ)) := by
    intro U hU hPU
    have hcapU : ∀ u ∈ Icc ms U, |T'.childC k u| ≤ 7 := fun u hu ↦ (hPU u hu).1
    have hlevU := hP_lev U hU hPU
    have hkhatU := hP_khat U hU hPU
    have hUts : U ≤ ts := hU.2
    have hUI : U ∈ Icc (T.t k) t₁ := ⟨ht0D.le.trans hU.1, hU.2.trans htst⟩
    obtain ⟨hbud, hfan, hlvl, hτU, hA4c⟩ :=
      chain_drive_man_budget NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts helapsed hrec
          hms U hU hcapU hkhatU
    have hrecU : ∀ s ∈ Icc (T.t k) U, StageCond T T' k s ∧ StagePDE Cg T' k s ∧
        StageJets Cε T' k s :=
      fun s hs ↦ hrec s ⟨hs.1, hs.2.trans hUts⟩
    obtain ⟨hwfU, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun U
        ⟨ht0D.trans_le hU.1, hUI.2⟩
      (fun s hs ↦ (hrecU s hs).2.1)
    have hrunU : IsPartialRun T T' k c βnext U :=
      Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U hrun hSR.t_mono.monotoneOn hUI
        (hdiffψ U ⟨hUI.1, hUts⟩)
    have hd := reduced_dressed_prefix Cg Cε T T' k hk hD.state c βnext U hrunU hU.1 hrecU hψ0
      (by linarith [hψ1, Real.pi_gt_three]) hlevU hwfU hA4c
      hτU hbud (fun u hu ↦ hcross u ⟨ht0D.le.trans hu.1, hu.2.trans hUts⟩) hfan hlvl
    exact ⟨hd, chain_drive_man_dressed NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
        helapsed hov hrec hwf hcross hms U hU hcapU hlevU hkhatU hd⟩
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hCms : T'.childC k ms = T'.psi0 (k + 1) := by
    have h := hrun.2.2.2.2.2.2.2.1 hmst1; rw [hX, one_mul] at h; exact h
  have hWms := hW ms (by rw [hminms]; exact ⟨ht0D.le, le_rfl⟩)
  have hP0 : P ms := by
    intro u hu
    have hueq : u = ms := le_antisymm hu.2 hu.1
    rw [hueq]
    constructor
    · rw [hCms, abs_of_pos hψ0]; linarith
    · have hk1 := hWms.2.2.2.2.2.2.2.1
      have hn : 0 < ‖T'.xiN k ms‖ := norm_pos_iff.2 (hηne ms ⟨ht0D.le, hms⟩)
      rw [hkhat_eq, le_div_iff₀ hn] at hk1
      change (1 / 2) * ‖T'.xiN k ms‖ ≤ lev ms
      linarith
  set Z : Set ℝ :=
    {u ∈ Icc (T.t k) ts | |T'.childC k u| ≤ 7 ∧ (1 / 2) * ‖T'.xiN k u‖ ≤ lev u} with hZ
  have hZ2 : IsClosed {u ∈ Icc (T.t k) ts | (1 / 2) * ‖T'.xiN k u‖ ≤ lev u} := by
    have hg : ContinuousOn (fun u ↦ lev u - (1 / 2) * ‖T'.xiN k u‖) (Icc (T.t k) ts) :=
      hlevc.sub (continuousOn_const.mul hnc)
    have := hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici, sub_nonneg]
  have hZclosed : IsClosed Z := by
    have hsub : {u ∈ Icc (T.t k) ts | (1 / 2) * ‖T'.xiN k u‖ ≤ lev u} ⊆
        {u ∈ Icc (T.t k) ts | lev u ≠ 0} := by
      intro u hu
      have hn : 0 < ‖T'.xiN k u‖ := norm_pos_iff.2 (hηne u hu.1)
      exact ⟨hu.1, by linarith [hu.2]⟩
    have hCa : ContinuousOn (fun u ↦ |T'.childC k u|)
        {u ∈ Icc (T.t k) ts | (1 / 2) * ‖T'.xiN k u‖ ≤ lev u} :=
      (hCc.mono hsub).abs
    have := hCa.preimage_isClosed_of_isClosed hZ2 (isClosed_Iic (a := (7 : ℝ)))
    convert this using 1
    ext u
    simp only [hZ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    tauto
  have hSet : {U ∈ Icc ms ts | ∀ s ∈ Icc ms U, P s} = Icc ms ts ∩ ⋂ u ∈ Icc ms ts,
      (fun U ↦ min u U) ⁻¹' Z := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨hUI, hPs⟩
      refine ⟨hUI, fun u hu ↦ ?_⟩
      have hm : min u U ∈ Icc ms U := ⟨le_min hu.1 hUI.1, min_le_right _ _⟩
      have hQ := hPs U ⟨hUI.1, le_rfl⟩ (min u U) hm
      exact ⟨⟨ht0D.le.trans hm.1, (min_le_left _ _).trans hu.2⟩, hQ⟩
    · rintro ⟨hUI, hall⟩
      refine ⟨hUI, fun s hs u' hu' ↦ ?_⟩
      have hu'I : u' ∈ Icc ms ts := ⟨hu'.1, (hu'.2.trans hs.2).trans hUI.2⟩
      have h := hall u' hu'I
      rw [min_eq_left (hu'.2.trans hs.2)] at h
      exact h.2
  have hclosed : IsClosed {U ∈ Icc ms ts | ∀ s ∈ Icc ms U, P s} := by
    rw [hSet]
    exact isClosed_Icc.inter (isClosed_biInter fun u _ ↦
        hZclosed.preimage (continuous_const.min continuous_id))
  have hopen : ∀ t ∈ Ico ms ts, (∀ s ∈ Icc ms t, P s) → ∃ ε > 0, ∀ s ∈ Ico t (t + ε),
      s ≤ ts → P s := by
    intro t ht hPs
    have hPt : P t := hPs t ⟨ht.1, le_rfl⟩
    have htI : t ∈ Icc ms ts := ⟨ht.1, ht.2.le⟩
    obtain ⟨-, hcap', hkhat', -⟩ := hstep t htI hPt
    have htI' : t ∈ Icc (T.t k) ts := ⟨ht0D.le.trans ht.1, ht.2.le⟩
    have hnt : 0 < ‖T'.xiN k t‖ := norm_pos_iff.2 (hηne t htI')
    have hlevt : 0.991 * ‖T'.xiN k t‖ ≤ lev t := by
      have := (hkhat' t ⟨ht.1, le_rfl⟩).1; rw [hkhat_eq, le_div_iff₀ hnt] at this; linarith
    have hCt : |T'.childC k t| ≤ 6.4 := hcap' t ⟨ht.1, le_rfl⟩
    have hg : ContinuousWithinAt (fun u ↦ lev u - 0.7 * ‖T'.xiN k u‖) (Icc (T.t k) ts) t :=
      (hlevc.sub (continuousOn_const.mul hnc)) t htI'
    rw [Metric.continuousWithinAt_iff] at hg
    obtain ⟨δ₁, hδ₁, hg₁⟩ := hg (0.29 * ‖T'.xiN k t‖) (by positivity)
    have hCw : ContinuousWithinAt (T'.childC k) {u ∈ Icc (T.t k) ts | lev u ≠ 0} t :=
      hCc t ⟨htI', by linarith⟩
    rw [Metric.continuousWithinAt_iff] at hCw
    obtain ⟨δ₂, hδ₂, hC₂⟩ := hCw 0.1 (by norm_num)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsts u hu ↦ ?_⟩
    rcases le_or_gt u t with hut | hut
    · exact hPt u ⟨hu.1, hut⟩
    · have huI : u ∈ Icc (T.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hsts⟩
      have hdist : dist u t < min δ₁ δ₂ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2, hu.2]
      have h1 := hg₁ huI (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at h1
      have hnu : 0 ≤ ‖T'.xiN k u‖ := norm_nonneg _
      have hlevu : 0.7 * ‖T'.xiN k u‖ < lev u := by
        have := (abs_lt.1 h1).1; linarith
      have hlevne : lev u ≠ 0 := by linarith
      have h2 := hC₂ ⟨huI, hlevne⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at h2
      constructor
      · have := abs_sub_abs_le_abs_sub (T'.childC k u) (T'.childC k t); linarith [le_of_lt h2]
      · linarith
  have hall := BoussinesqBlowup.Kit.continuity_induction ms ts hms P hP0 hclosed hopen
  have hPts : P ts := hall ts ⟨hms, le_rfl⟩
  obtain ⟨hdF, hcapF, hkhatF, hcrossF, hfloorF, hcoastF, hlowF, hAratF, hbundleF, hthetaF⟩ :=
    hstep ts ⟨hms, le_rfl⟩ hPts
  have hlevF := hP_lev ts ⟨hms, le_rfl⟩ hPts
  refine ⟨hcrossF, hfloorF, ?_, fun s hs ↦ hlevF s ⟨ht0D.le.trans hs.1, hs.2⟩, hbundleF, hAratF,
      hkhatF, hcoastF, hlowF,
    hdF, hthetaF⟩
  have := hcapF ts ⟨hms, le_rfl⟩
  linarith [(abs_le.1 this).2]

/-- On the manoeuvre the child tilt stays at most `32/5`. -/
theorem chain_drive_man_cap {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) ts, T'.childC k u ≤ 32 / 5 := by
  obtain ⟨_, _, -, ht0D, _, htst, -, -, -, -, -, -, -, hψ0, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  set ms := T'.manStart (k + 1)
  obtain ⟨-, -, -, hlev, -, -, hkhat, -, hlow, hd, -⟩ :=
    chain_drive_manoeuvre NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts helapsed hov
      hrec hwf hcross hms
  obtain ⟨hW, -, -⟩ := chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hwf
  have hminms : min ts ms = ms := min_eq_right hms
  have hlevU : ∀ u ∈ Icc (T.t k) ts, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u) := by grind
  have hkhatU : ∀ u ∈ Icc ms ts, 1 / 2 ≤ T'.khat k u := fun u hu ↦ by linarith [(hkhat u hu).1]
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
    intro a b hab
    unfold TowerData.slow
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hψ0.le (Real.sqrt_nonneg _))
  have hσψ : 0 ≤ T'.psi0 (k + 1) * T'.sigmaFlat k :=
    mul_nonneg hψ0.le (by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _)
  have hcapU : ∀ u ∈ Icc ms ts, |T'.childC k u| ≤ 7 := by
    intro u hu
    rw [abs_le]
    refine ⟨by linarith [hlow u hu], ?_⟩
    have huI : u ∈ Icc (T.t k) t₁ := ⟨ht0D.le.trans hu.1, hu.2.trans htst⟩
    have htku : T.t k < u := ht0D.trans_le hu.1
    have helapsedU : ms ≤ u → (u - ms) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8 := fun _ ↦
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hσψ) (helapsed hms)
    have hovU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k u ≤ sv + c.D + 1 / 20 :=
      fun sv hsv ↦ (hslow_mono u ts hu.2).trans (hov sv hsv)
    have hrecU : ∀ s ∈ Icc (T.t k) u, StageCond T T' k s ∧ StagePDE Cg T' k s ∧
        StageJets Cε T' k s :=
      fun s hs ↦ hrec s ⟨hs.1, hs.2.trans hu.2⟩
    obtain ⟨hwfU, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        u ⟨htku, huI.2⟩
      (fun s hs ↦ (hrecU s hs).2.1)
    have hcrossU : ∀ s ∈ Icc (T.t k) u, T'.LeverCross (T'.epsJ Cε) k s :=
      fun s hs ↦ hcross s ⟨hs.1, hs.2.trans hu.2⟩
    exact (chain_drive_manoeuvre NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun u huI helapsedU
        hovU hrecU hwfU
      hcrossU hu.1).2.2.1
  have h64 :=
    (chain_drive_man_dressed NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
        helapsed hov hrec hwf
    hcross hms ts ⟨hms, le_rfl⟩ hcapU hlevU hkhatU hd).1
  intro u hu
  have h := (abs_le.1 (h64 u hu)).2
  norm_num at h ⊢
  linarith

/-- The drive of the whole stage up to `ts`: the drive records and the class facts of Theorem R. -/
theorem chain_drive {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s) :
    StageDrive T T' k ts ∧ TowerEstimates.TowerData.ClassFacts T' k ts := by
  obtain ⟨_, hk, htk', ht0D, htks, _, _, _, _, hlay, -, -, -, hψ0, hσpos, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  set ms := T'.manStart (k + 1)
  obtain ⟨hWf, hwin, hwinlow, -⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hwf
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hman : ms ≤ ts → _ := fun hms ↦
    chain_drive_manoeuvre NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts helapsed hov
      hrec hwf hcross hms
  obtain ⟨hexc, hclock, hsteer, hdiff⟩ :=
    chain_drive_classfacts NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
    hrec (fun hms ↦ (hman hms).2.2.2.2.1)
  have hwinC : ∀ u ∈ Icc (T.t k) (min ts ms), -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ≤
      T'.childC k u := by
    intro u hu
    have hz := (hWf u hu).2.2.2.2.2.1
    have hC : T'.childC k u = T'.psi0 (k + 1) * T'.childZ k u := by
      unfold TowerData.childZ; field_simp
    rw [hX, one_mul, hC]; nlinarith
  refine ⟨⟨fun _ hlt ↦ ?_, fun hms ↦ (hman hms).1, fun hms ↦ (hman hms).2.1 ts ⟨hms, le_rfl⟩, ?_,
    fun hms ↦ (hman hms).2.2.1, fun _ hms ↦ hwinlow hms, fun u hu ↦ ⟨fun hum ↦ ?_, fun hum ↦ ?_⟩,
    fun u hu hmsu hslow ↦ ?_, hsteer⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : min ts ms = ts := min_eq_left hlt.le
    rw [this] at hwin
    have hσ : 0 < T.sigmaFlat (k - 1) := by rw [← (hlay (k - 1) (by omega)).2.2.2.1]; exact hσpos
    have h2 : 0.96 / T.sigmaFlat (k - 1) ≤ 1.09 / T.sigmaFlat (k - 1) :=
      div_le_div_of_nonneg_right (by norm_num) hσ.le
    linarith
  · rcases le_or_gt ms ts with hms | hlt
    · exact (hman hms).2.2.2.1 ts ⟨hms, le_rfl⟩
    · exact (hWf ts ⟨htks, le_min le_rfl hlt.le⟩).2.2.2.2.1
  · exact hwinC u ⟨hu.1, le_min hu.2 hum.le⟩
  · exact (hman (hum.trans hu.2)).2.2.2.2.2.2.2.2.1 u ⟨hum, hu.2⟩
  · exact (hman (hmsu.trans hu.2)).2.2.2.2.2.2.2.1 u ⟨hmsu, hu.2⟩ hslow
  · intro t' ht'; rw [htk'] at ht'; exact hexc t' ht'
  · exact ⟨by rw [htk']; exact htks, helapsed⟩
  · change min ts ms - T'.t k ≤ 1.09 / T'.sigmaFlat (k - 1)
    rw [htk', (hlay (k - 1) (by omega)).2.2.2.1]
    exact hwin.trans (div_le_div_of_nonneg_right (by norm_num)
        (le_of_lt (by rw [← (hlay (k - 1) (by omega)).2.2.2.1]; exact hσpos)))
  · intro t' ht'; rw [htk'] at ht'; exact hclock t' ht'
  · intro t' ht'; rw [htk'] at ht'; exact (hsteer t' ht').trans (by norm_num)
  · rw [htk']; exact hdiff

end Tower
end BoussinesqBlowup
