/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.StageStep.Landing.Prefix.DressingBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.StageHyps.StateTransport

/-!
# The class facts of the drive

Proves the class facts of the drive during the manoeuvre (`chain_drive_classfacts`): the parent's
tilt and vorticity stay in their bands, consecutive unit wave vectors stay close
(`chain_drive_classfacts_aux_fanstep`), and the stirrer turns at speed at most `0.02` on the free
window and `0.1` during the manoeuvre. The stage hypotheses `HStageHyps` and the transport of the
state are in `BoussinesqBlowup.StageStep.NextStage.StageHyps.StateTransport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The parent's tilt is zero before the manoeuvre and lies in `[0, 1.35 psi0]` after it. -/
private theorem chain_drive_classfacts_aux_excursion {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hdress : (T'.manStart (k + 1) ≤ ts → ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))))
    (hϖ : T'.manStart (k + 1) ≤ ts → 0 < T'.varpiS k) :
    ∀ t' ∈ Icc (T.t k) ts, (t' ≤ T'.manStart (k + 1) → T'.tauTilt k t' = 0) ∧
      (T'.manStart (k + 1) ≤ t' → 0 ≤ T'.tauTilt k t' ∧
        T'.tauTilt k t' ≤ 1.35 * T'.psi0 (k + 1)) := by
  obtain ⟨_, hk, _, _, htks, htst, _, _, _, _, -, -, -, hψ0, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hdiff, -, -⟩ := chain_drive_classfacts_aux_diff NStar Cg Cε Nrow Kexp T k βnext hD c
      T' t₁ hrun ts hts
  have hrunS : IsPartialRun T T' k c βnext ts :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun hSR.t_mono.monotoneOn hts
      (hdiff ts ⟨htks, le_rfl⟩)
  obtain ⟨-, hPDE, -⟩ := hrec ts ⟨htks, le_rfl⟩
  obtain ⟨⟨Rk, -, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  have hpe : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) ts) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) ts, |T'.ψ t' - ψref t'| < Real.pi / 2 := by
    rcases le_or_gt (T'.manStart (k + 1)) ts with hms | hlt
    · obtain ⟨ψref, pe, hinit, hlaw, hdec, hpe, -, -⟩ := hdress hms
      obtain ⟨-, -, -, hnew, -⟩ :=
        chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
            hrun ts hts hrec
      have hψ1 := (hnew hms).2.1
      refine ⟨ψref, hinit, fun t' ht' ↦
          (hlaw t' ⟨ht'.1, ht'.2.trans htst⟩).mono (Icc_subset_Icc le_rfl htst),
        fun t' ht' ↦ ?_⟩
      rw [hdec t' ht', add_sub_cancel_left]
      obtain ⟨hs0, hsle⟩ := chain_drive_classfacts_aux_slow T' k (hϖ hms) t' ts ht'.1 ht'.2
      obtain ⟨h1, h2⟩ := hpe (T'.slow k t') ⟨hs0, hsle⟩
      rw [abs_of_nonneg h1]; linarith [Real.pi_gt_three]
    · exact ⟨T'.ψ, rfl, fun t' ht' ↦ absurd (ht'.1.trans ht'.2) (not_le.2 hlt),
        fun t' ht' ↦ absurd (ht'.1.trans ht'.2) (not_le.2 hlt)⟩
  have htilt := lever_tilt_eq_excursion T T' k hk c βnext ts hrunS Cg hD.state hHk.wf hpe
  intro t' ht'
  refine ⟨fun hle ↦ htilt.1 t' ⟨ht'.1, le_min ht'.2 hle⟩, fun hms ↦ ?_⟩
  obtain ⟨ψref, pe, hinit, hlaw, hdec, hpe', -, -⟩ := hdress (hms.trans ht'.2)
  have hms1 : T'.manStart (k + 1) ≤ ts := hms.trans ht'.2
  have hτ := htilt.2.2.2 hms1 ψref hinit
    (fun u hu ↦ (hlaw u ⟨hu.1, hu.2.trans htst⟩).mono (Icc_subset_Icc le_rfl htst))
      t' ⟨hms, ht'.2⟩
  rw [hτ, hdec t' ⟨hms, ht'.2⟩, add_sub_cancel_left]
  obtain ⟨hs0, hsle⟩ := chain_drive_classfacts_aux_slow T' k (hϖ hms1) t' ts hms ht'.2
  exact hpe' (T'.slow k t') ⟨hs0, hsle⟩

/-- The wave vector of a layer with a matching recipe never vanishes. -/
private theorem chain_drive_classfacts_aux_xi_ne {κ : ℝ} {Pr : Profiles}
    (T' : TowerData κ Pr) (m : ℕ)
    (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T'.P m).M (T'.bg m τ')) (hR : T'.IsKinOn m τ' R)
    (hwf : (T'.bg m τ').WellFormed)
    (hunit : ∀ s ∈ Icc (T'.tIn m) τ', IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m (T'.tIn m) s = (T'.Phi m (T'.tIn m) (T'.tIn m)).comp
        (Ring.inverse (T'.Phi m s (T'.tIn m)))) :
    ∀ u ∈ Icc (T'.tIn m) τ', T'.xiN m u ≠ 0 := by
  intro u hu
  have hM := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T'.P m)
  have hm0 : m ≠ 0 := by omega
  have hJ : Icc (T'.bg m τ').tIn (T'.bg m τ').τ = Icc (T'.tIn m) τ' := rfl
  have htr := xiN_eq_adjoint_propagator (T'.bg m τ') hwf (T'.P m).M hM R.Xt R.phase R.Phi R.flow u
      (by rw [hJ]; exact hu)
  have hX : Analysis.Poly.eval (R.Xt u) = T'.X m u := by funext x; exact hR.X_eq u hu x
  have hxiR : R.xiN u = T'.xiN m u := by
    rw [TowerData.xiN, ite_eq_right hm0, RecipeKin.xiN, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have h0 : T'.tIn m ∈ Icc (T'.tIn m) τ' := ⟨le_rfl, hwf.tIn_lt.le⟩
  have hPhi : R.Phi (T'.bg m τ').tIn u = T'.Phi m (T'.tIn m) u := hR.Phi_eq u hu (T'.tIn m) h0
  have hinit : T'.Phi m (T'.tIn m) (T'.tIn m) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hR.Phi_eq (T'.tIn m) h0 (T'.tIn m) h0]
    exact R.flow.init (T'.tIn m) (by rw [hJ]; exact h0)
  obtain ⟨hU, hco⟩ := hunit u hu
  have hPhiU : IsUnit (T'.Phi m (T'.tIn m) u) := by
    rw [hco, hinit, ContinuousLinearMap.id_comp]; exact hU.ringInverse
  have hadjU : IsUnit (ContinuousLinearMap.adjoint (T'.Phi m (T'.tIn m) u)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hPhiU.star
  have hseed : (T'.bg m τ').seedDir ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : R2 ↦ inner ℝ v (T'.bg m τ').e1') h
    simp only [inner_zero_left] at h1
    unfold Background.seedDir at h1
    rw [inner_sub_left, inner_smul_left] at h1
    have he1 : inner ℝ (T'.bg m τ').e1' (T'.bg m τ').e1' = 1 := by
      unfold Background.e1'; rw [real_inner_self_eq_norm_sq]
      have := (WindowKit.child_sweep_band_aux_frame (frameE1 (T'.bg m τ').frame)).2.2.2.2
      rw [this]; simp [frameE1, e]
    have he21 : inner ℝ (T'.bg m τ').e2' (T'.bg m τ').e1' = 0 := by
      unfold Background.e1' Background.e2'
      rw [inner_coord]; simp [frameE1, frameE2, e]; ring
    rw [he1, he21] at h1; simp at h1
  intro hzero
  rw [← hxiR] at hzero
  have hzero' : ContinuousLinearMap.adjoint (T'.Phi m (T'.tIn m) u) (T'.bg m τ').seedDir = 0 := by
    rw [← hPhi, ← htr]; exact hzero
  obtain ⟨w, hw⟩ := hadjU
  have h3 : (w : R2 →L[ℝ] R2) (T'.bg m τ').seedDir = 0 := by rw [hw]; exact hzero'
  have h4 : ((w⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) ((w : R2 →L[ℝ] R2) (T'.bg m τ').seedDir) =
      (T'.bg m τ').seedDir := by
    rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  rw [h3, map_zero] at h4
  exact hseed h4.symm

/-- The parent's vorticity stays in `[0, 3 sigmaFlat k]` on the stage. -/
private theorem chain_drive_classfacts_aux_clock {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hdress : (T'.manStart (k + 1) ≤ ts → ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))))) :
    ∀ t' ∈ Icc (T.t k) ts, 0 ≤ T'.Omega k t' ∧ T'.Omega k t' ≤ 3.0 * T'.sigmaFlat k := by
  obtain ⟨hκ, hk, htk, ht0D, htks, htst, _, htInk, htkm1, hlay, -, -, hψk, hψ0, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  have hshear := fun t (ht : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1)))) ↦
    chain_drive_window_aux_shear NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have h30 : (3.0 : ℝ) = 3 := by norm_num
  intro t' ht'
  rcases le_or_gt t' (T'.manStart (k + 1)) with hwin | hman
  · obtain ⟨-, hΩ0, -⟩ := hshear t' ⟨ht'.1, le_min ht'.2 hwin⟩
    rw [hΩ0, h30]; exact ⟨le_rfl, by positivity⟩
  have hms : T'.manStart (k + 1) ≤ ts := hman.le.trans ht'.2
  obtain ⟨ψref, pe, _, _, _, _, -, hΩup⟩ := hdress hms
  obtain ⟨_, hPDE, -⟩ := hrec ts ⟨htks, le_rfl⟩
  constructor
  swap
  · have hsq := ((chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec).2.2.2.1 hms).2.2.2
    linarith [hΩup t' ⟨hman.le, ht'.2⟩]
  · obtain ⟨⟨Rk, hRk, hAmp, Kk, hHk, hGk, -⟩, -⟩ := hPDE k hk le_rfl
    have hxi : ∀ u ∈ Icc (T'.tIn k) ts, T'.xiN k u ≠ 0 := by
      refine chain_drive_classfacts_aux_xi_ne T' k hk ts Rk hRk hHk.wf (fun s hs ↦ ?_)
      obtain ⟨h1, h2, -, -⟩ := (hrun.2.2.2.2.2.2.2.2.2.2.2.1 k hk (by omega)).2.2 s
          ⟨hs.1, hs.2.trans htst⟩
        (T'.tIn k) ⟨le_rfl, (hs.1.trans hs.2).trans htst⟩
      exact ⟨h1, h2⟩
    have hA4 : 0 < T'.Aflat4 k := by
      have h := hGk.Aflat.1
      have : (T'.bg k ts).Aflat = T'.Aflat4 k := by
        simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
            TowerData.bg, min_self,
          min_eq_left (show T'.tIn k ≤ ts by rw [htInk]; exact htkm1.le.trans htks)]
      rw [this] at h; linarith
    have hNm : 0 < T'.N (k - 1) := by
      unfold TowerData.N; split_ifs
      · rw [hrun.1.base]; exact T.base.N0_pos
      · exact Real.exp_pos _
    have hNmeq : T'.N (k - 1) = T.N (k - 1) := by
      unfold TowerData.N
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
      · rw [h0]; simp [hrun.1.base]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), (hrun.1.params (k - 1) (by omega)).1]
    have hrampk : T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T'.t k := by
      rw [htInk, hNmeq, htk]; exact hSR.ramp_end k hk le_rfl
    have hramp1 : ∀ u ∈ Icc (T.t k) ts, T'.ramp k u = 1 := by
      intro u hu
      unfold TowerData.ramp; apply Pr.hw.one
      have h1 : (T'.N (k - 1))⁻¹ ≤ u - T'.tIn k := by rw [htk] at hrampk; linarith [hu.1]
      calc (1 : ℝ) = T'.N (k - 1) * (T'.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNm.ne']
        _ ≤ T'.N (k - 1) * (u - T'.tIn k) := mul_le_mul_of_nonneg_left h1 hNm.le
    have hϖ : 0 < T'.varpiS k := by
      obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
      have hAm := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
      rw [le_div_iff₀ (hlay k le_rfl).1] at hAm
      exact mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ (lt_of_lt_of_le (mul_pos (Real.exp_pos _)
        (hlay k le_rfl).1) hAm)))
    have hτ := chain_drive_classfacts_aux_excursion NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hdress (fun _ ↦ hϖ)
    have hψ1 := ((chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c
      T' t₁ hrun ts hts hrec).2.2.2.1 hms).2.1
    have hgeo : ∀ u ∈ Icc (T'.t k) ts, T'.Theta k u < 0 ∧ -(Real.pi / 2) < T'.phiAng k u := by
      intro u hu
      rw [htk] at hu
      obtain ⟨hSCu, -, -⟩ := hrec u hu
      have hAu := (hSCu.2.2.2.2.1 u ⟨hu.1, le_rfl⟩).1
      rw [le_div_iff₀ (hlay k le_rfl).1] at hAu
      have hApos : 0 < T'.Agrad k u :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay k le_rfl).1) hAu
      have hg : 0 ≤ T'.growth k u := by
        have hJ : u ∈ Icc (T'.bg k ts).tIn (T'.bg k ts).τ := by
          change u ∈ Icc (T'.tIn k) ts; rw [htInk]; exact ⟨htkm1.le.trans hu.1, hu.2⟩
        have h := (hAmp u hJ).1
        have heq : Rk.growth u = T'.growth k u := by
          change Rk.Rhat u (T'.bg k ts).tIn (e 0) 0 = T'.Rhat k u (T'.tIn k) (e 0) 0
          have h0 : (T'.bg k ts).tIn = T'.tIn k := rfl
          rw [h0, hRk.Rhat_eq (T'.tIn k) (by rw [htInk]; exact ⟨le_rfl, htkm1.le.trans htks⟩) u
            (by rw [htInk]; exact ⟨htkm1.le.trans hu.1, hu.2⟩)]
        rw [← heq]; exact h
      have hseed : 0 < (T'.P k).thetaSeed := by
        unfold LayerParams.thetaSeed LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
      have hΘle : T'.Theta k u ≤ 0 := by
        unfold TowerData.Theta; rw [ite_eq_right hk0, hramp1 u hu]; unfold TowerData.sgnAmp
        have : 0 ≤ 1 * (T'.P k).thetaSeed * T'.growth k u := by positivity
        linarith
      have hΘne : T'.Theta k u ≠ 0 := fun h0 ↦ by
        unfold TowerData.Agrad at hApos; simp [h0] at hApos
      refine ⟨lt_of_le_of_ne hΘle hΘne, ?_⟩
      have hτrange : 0 ≤ T'.tauTilt k u ∧ T'.tauTilt k u < Real.pi / 2 := by
        rcases le_or_gt u (T'.manStart (k + 1)) with h | h
        · rw [(hτ u hu).1 h]; exact ⟨le_rfl, by linarith [Real.pi_gt_three]⟩
        · obtain ⟨h1, h2⟩ := (hτ u hu).2 h.le
          exact ⟨h1, by linarith [Real.pi_gt_three]⟩
      have hne : T'.xiN k u ≠ 0 := hxi u ⟨by rw [htInk]; exact htkm1.le.trans hu.1, hu.2⟩
      have hw : |Complex.arg (T'.zc k u * (starRingEnd ℂ) Complex.I)| < Real.pi / 2 := by
        rw [abs_lt]
        unfold TowerData.tauTilt at hτrange
        constructor <;> linarith [Real.pi_gt_three]
      rcases Complex.abs_arg_lt_pi_div_two_iff.1 hw with hre | hzero
      · have him : 0 < (T'.zc k u).im := by
          have : (T'.zc k u * (starRingEnd ℂ) Complex.I).re = (T'.zc k u).im := by
            simp [Complex.mul_re]
          linarith [this ▸ hre]
        unfold TowerData.phiAng
        linarith [Complex.arg_nonneg_iff.2 him.le, Real.pi_gt_three]
      · exfalso; apply hne
        have hz : T'.zc k u = 0 := (mul_eq_zero.1 hzero).resolve_right (by simp)
        unfold TowerData.zc at hz
        ext i; fin_cases i
        exacts [congrArg Complex.re hz, congrArg Complex.im hz]
    have hode := reduced_dressed_prefix_aux_lever T' k hk hκ ts Rk hRk hHk.wf hA4 hNm hrampk hxi
      (fun u hu ↦ (hgeo u hu).1) (fun u hu ↦ (hgeo u hu).2)
    have hΩms : T'.Omega k (T'.manStart (k + 1)) = 0 :=
      (hshear (T'.manStart (k + 1)) ⟨ht0D.le, le_min hms le_rfl⟩).2.1
    have hodeW := WindowKit.lever_shear_zero_on_window_aux_ode T' k ts Rk hRk
        (by rw [htInk]; exact htkm1.le.trans htks)
    have hWc : ContinuousOn (T'.whatD k) (Icc (T.t k) ts) :=
      fun t ht ↦
        ((hodeW t ⟨by rw [htInk]; exact htkm1.le.trans ht.1, ht.2⟩).2.continuousWithinAt).mono
        (Icc_subset_Icc (by rw [htInk]; exact htkm1.le) le_rfl)
    have hΩc : ContinuousOn (T'.Omega k) (Icc (T.t k) ts) := by
      have h :=
        (continuousOn_const (c := TowerData.sgnAmp * (T'.nu k * (T'.P k).thetaSeed))).mul hWc
      refine h.congr (fun u hu ↦ ?_)
      change T'.Omega k u = TowerData.sgnAmp * (T'.nu k * (T'.P k).thetaSeed) * T'.whatD k u
      unfold TowerData.Omega; rw [ite_eq_right hk0, hramp1 u hu]; ring
    have hmono := WindowKit.window_transport_estimates_aux_mono (T'.Omega k)
      (fun u ↦ κ * T'.Agrad k u * Real.sin (T'.tauTilt k u)) (T'.manStart (k + 1)) t'
      (hΩc.mono (Icc_subset_Icc ht0D.le ht'.2))
      (fun u hu ↦ hode u ⟨by rw [htk]; exact ht0D.trans hu.1, lt_of_lt_of_le hu.2 ht'.2⟩)
      (fun u hu ↦ by
        have hτu := (hτ u ⟨ht0D.le.trans hu.1.le, hu.2.le.trans ht'.2⟩).2 hu.1.le
        have hsin : 0 ≤ Real.sin (T'.tauTilt k u) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hτu.1 (by linarith [Real.pi_gt_three])
        have hA : 0 ≤ T'.Agrad k u := by unfold TowerData.Agrad; positivity
        change 0 ≤ κ * T'.Agrad k u * Real.sin (T'.tauTilt k u)
        positivity) t' ⟨hman.le, le_rfl⟩
    rw [hΩms] at hmono; exact hmono

/-- For unit vectors at angle `δ`, `(v_0 - w_0)^2 ≤ δ^2` and `‖v - w‖^2 ≤ δ^2`. -/
theorem chain_drive_classfacts_aux_fan (v w : R2) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (δ : ℝ)
    (hcos : Real.cos δ = inner ℝ v w) : (v 0 - w 0) ^ 2 ≤ δ ^ 2 ∧ ‖v - w‖ ^ 2 ≤ δ ^ 2 := by
  have h1 : ‖v - w‖ ^ 2 = 2 - 2 * inner ℝ v w := by
    rw [@norm_sub_sq_real, hv, hw]; ring
  have h2 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have h3 : (v 0 - w 0) ^ 2 ≤ ‖v - w‖ ^ 2 := by
    have := (WindowKit.child_sweep_band_aux_frame (v - w)).2.2.2.2
    simp only [PiLp.sub_apply] at this
    rw [this]; nlinarith [sq_nonneg (v 1 - w 1)]
  constructor <;> nlinarith

/-- The older jet errors times their rates sum to at most `5e-6`. -/
theorem chain_drive_classfacts_aux_err0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i ≤ 5e-6 := by
  obtain ⟨hθb, hfrak, _, -, hsum⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hepsJ : ∀ i ≤ k, T'.epsJ Cε i = T.epsJ Cε i := by
    intro i hi
    unfold TowerData.epsJ TowerData.gaugeJ
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp
    · have hN : T'.N i = T.N i := by
        unfold TowerData.N
        rw [ite_eq_right (by omega), ite_eq_right (by omega), (hrun.1.params i hi).1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hN, (hrun.1.params i hi).1]
  obtain ⟨hab1, -⟩ := hD.abs10
  have hεσ : ∀ i < k, T'.epsJ Cε i * T'.sigmaFlat i ≤ 2.74e-5 * T.frakA i ^ (-(1 / 6 : ℝ)) := by
    intro i hi
    rw [hepsJ i hi.le]
    obtain ⟨_, hε⟩ := hab1 i (by omega)
    obtain ⟨ha5, hσ, -⟩ := hfrak i hi.le
    have hSched : T.psi0Sched (i + 1) = T.steerSched (i + 1) * T.frakA i ^ (-(1 / 3 : ℝ)) := by rfl
    have he : Real.exp (-0.05) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have he0 : 0 < Real.exp (-0.05) := Real.exp_pos _
    have hε' : T.epsJ Cε i ≤ 2.7e-4 * T.psi0Sched (i + 1) ^ 2 := by
      refine hε.trans ?_
      have : (Real.exp (-0.05) * T.psi0Sched (i + 1)) ^ 2 ≤ T.psi0Sched (i + 1) ^ 2 := by
        rw [mul_pow]; nlinarith [pow_le_one₀ he0.le he (n := 2), sq_nonneg (T.psi0Sched (i + 1))]
      nlinarith
    have ha0 : 0 < T.frakA i := by linarith
    have hkey : Real.sqrt (T.frakA i) * (T.frakA i ^ (-(1 / 3 : ℝ))) ^ 2 =
        T.frakA i ^ (-(1 / 6 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
      norm_num
    have hθ2 : T.steerSched (i + 1) ^ 2 ≤ 0.1013 := by
      have := hθb (i + 1) (by omega); nlinarith
    have hprod : T'.sigmaFlat i * T.psi0Sched (i + 1) ^ 2 ≤
        0.1013 * T.frakA i ^ (-(1 / 6 : ℝ)) := by
      rw [hσ, hSched, mul_pow, show Real.sqrt (T.frakA i) *
          (T.steerSched (i + 1) ^ 2 * (T.frakA i ^ (-(1 / 3 : ℝ))) ^ 2)
        = T.steerSched (i + 1) ^ 2 *
          (Real.sqrt (T.frakA i) * (T.frakA i ^ (-(1 / 3 : ℝ))) ^ 2) by ring, hkey]
      exact mul_le_mul_of_nonneg_right hθ2 (Real.rpow_nonneg ha0.le _)
    have hσ0 : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
    calc T.epsJ Cε i * T'.sigmaFlat i ≤ (2.7e-4 * T.psi0Sched (i + 1) ^ 2) * T'.sigmaFlat i :=
          mul_le_mul_of_nonneg_right hε' hσ0
      _ = 2.7e-4 * (T'.sigmaFlat i * T.psi0Sched (i + 1) ^ 2) := by ring
      _ ≤ 2.7e-4 * (0.1013 * T.frakA i ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ 2.74e-5 * T.frakA i ^ (-(1 / 6 : ℝ)) := by
        nlinarith [Real.rpow_nonneg ha0.le (-(1 / 6 : ℝ))]
  have ha6 : ∀ i ≤ k, 0 ≤ T.frakA i ^ (-(1 / 6 : ℝ)) := fun i hi ↦
    Real.rpow_nonneg (by linarith [(hfrak i hi).1]) _
  have hsumk : (∑ i ∈ Finset.range k, T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
    refine le_trans ?_ hsum
    rw [Finset.sum_range_succ]
    linarith [ha6 k le_rfl]
  calc ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i
      ≤ ∑ i ∈ Finset.range k, 2.74e-5 * T.frakA i ^ (-(1 / 6 : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ hεσ i (Finset.mem_range.1 hi)
    _ = 2.74e-5 * ∑ i ∈ Finset.range k, T.frakA i ^ (-(1 / 6 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 2.74e-5 * 0.151 := mul_le_mul_of_nonneg_left hsumk (by norm_num)
    _ ≤ 5e-6 := by norm_num

/-- At a time of the stage the frequencies are positive, the wave vectors of layers `0` to `k` do
not vanish, and their unit vectors are `(-sin τ, cos τ)` for the tilts `τ`. -/
private theorem xi_ne_zero_and_unitVec_eq_trig {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (htI : t ∈ Icc (T.t k) ts) :
    (∀ i, 0 < T'.N i) ∧ (∀ i ≤ k, T'.xi i t ≠ 0) ∧ (∀ i ≤ k, T'.xiN i t ≠ 0) ∧
    (∀ i ≤ k, ‖unitVec (T'.xi i t)‖ = 1) ∧
    ∀ i ≤ k, (unitVec (T'.xi i t)) 1 = Real.cos (T'.tauTilt i t) ∧ (unitVec (T'.xi i t)) 0 =
      -Real.sin (T'.tauTilt i t) := by
  obtain ⟨-, hk, htk, -, -, -, -, -, -, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hSCt, -, -⟩ := hrec t htI
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦ by
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (hij.trans hjk) hjk hij
  have htk_le : T'.t k ≤ t := by rw [htk]; exact htI.1
  have hN : ∀ i, 0 < T'.N i := by
    intro i; unfold TowerData.N; split_ifs
    · rw [hrun.1.base]; exact T.base.N0_pos
    · exact Real.exp_pos _
  have hAgrad_pos : ∀ i ≤ k, 0 < T'.Agrad i t := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hf : ∀ s, ‖frameE2 (T'.ψ s)‖ = 1 := fun s ↦ by
        have h5 := (WindowKit.child_sweep_band_aux_frame (frameE2 (T'.ψ s))).2.2.2.2
        have h2 : ‖frameE2 (T'.ψ s)‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
        nlinarith [norm_nonneg (frameE2 (T'.ψ s))]
      have : T'.Agrad 0 t = T'.Aflat 0 := by
        change T'.Agrad 0 t = T'.Agrad 0 (T'.t 0)
        unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
        simp [norm_smul, hf]
      rw [this]; exact (hlay 0 (by omega)).1
    · rcases eq_or_lt_of_le hi with hik | hik
      · subst hik
        have h := (hSCt.2.2.2.2.1 t ⟨htI.1, le_rfl⟩).1
        rw [le_div_iff₀ (hlay i le_rfl).1] at h
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay i le_rfl).1) h
      · have hIL := (hSCt.2.2.1 i hpos hik.le).1
        have hti : T'.t i ≤ t := (hmono _ _ hik.le le_rfl).trans htk_le
        have htIn : T'.tIn i ≤ t := by
          change T'.t (i - 1) ≤ t; exact (hmono _ _ (by omega) le_rfl).trans htk_le
        have := (hIL.A_window t ⟨htIn, le_rfl⟩ hti).1
        linarith [(hlay i hik.le).1]
  have hxine : ∀ i ≤ k, T'.xi i t ≠ 0 := by
    intro i hi hzero
    have h2 : T'.Agrad i t = 0 := by unfold TowerData.Agrad; rw [hzero, norm_zero, mul_zero]
    linarith [hAgrad_pos i hi]
  have hxiNne : ∀ i ≤ k, T'.xiN i t ≠ 0 := by
    intro i hi h; apply hxine i hi; unfold TowerData.xi; rw [h, smul_zero]
  have hunit : ∀ i ≤ k, ‖unitVec (T'.xi i t)‖ = 1 := by
    intro i hi
    unfold unitVec
    rw [norm_smul, one_div, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hxine i hi))]
  have htrig : ∀ i ≤ k, (unitVec (T'.xi i t)) 1 = Real.cos (T'.tauTilt i t) ∧
      (unitVec (T'.xi i t)) 0 = -Real.sin (T'.tauTilt i t) := by
    intro i hi
    have htr := WindowKit.child_sweep_band_aux_trig (unitVec (T'.xi i t)) (hunit i hi)
    have hc : 0 < T'.N i / ‖T'.xi i t‖ := div_pos (hN i) (norm_pos_iff.2 (hxine i hi))
    have hv : unitVec (T'.xi i t) = (T'.N i / ‖T'.xi i t‖) • T'.xiN i t := by
      unfold unitVec TowerData.xi; rw [smul_smul]; congr 1; field_simp
    have harg : Complex.arg ((⟨(unitVec (T'.xi i t)) 0, (unitVec (T'.xi i t)) 1⟩ : ℂ) *
        (starRingEnd ℂ) Complex.I) = T'.tauTilt i t := by
      unfold TowerData.tauTilt TowerData.zc
      rw [hv]
      have hce :
          (⟨((T'.N i / ‖T'.xi i t‖) • T'.xiN i t) 0, ((T'.N i / ‖T'.xi i t‖) • T'.xiN i t) 1⟩ : ℂ) =
          ((T'.N i / ‖T'.xi i t‖ : ℝ) : ℂ) * (⟨T'.xiN i t 0, T'.xiN i t 1⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [hce, mul_assoc]
      exact Complex.arg_real_mul _ hc
    rw [harg] at htr; exact htr
  exact ⟨hN, hxine, hxiNne, hunit, htrig⟩

/-- The cosine of the angle between consecutive layers is the inner product of their unit wave
vectors. -/
private theorem cos_delta_eq_inner_unitVec {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (t : ℝ) (hN : ∀ i, 0 < T'.N i) (hxiNne : ∀ i ≤ k, T'.xiN i t ≠ 0) (j : ℕ) (hj : j < k) :
    Real.cos (T'.delta j t) = inner ℝ (unitVec (T'.xi j t)) (unitVec (T'.xi (j + 1) t)) := by
  unfold TowerData.delta
  have hzne : ∀ i ≤ k, T'.zc i t ≠ 0 := fun i hi h ↦ hxiNne i hi (by
    unfold TowerData.zc at h
    ext l; fin_cases l
    exacts [congrArg Complex.re h, congrArg Complex.im h])
  have hw : T'.zc j t * (starRingEnd ℂ) (T'.zc (j + 1) t) ≠ 0 :=
    mul_ne_zero (hzne j hj.le) (by rw [map_ne_zero]; exact hzne (j + 1) hj)
  rw [Complex.cos_arg hw, Complex.norm_mul, Complex.norm_conj]
  have hre : (T'.zc j t * (starRingEnd ℂ) (T'.zc (j + 1) t)).re =
      inner ℝ (T'.xiN j t) (T'.xiN (j + 1) t) := by
    unfold TowerData.zc; rw [inner_coord]; simp [Complex.mul_re]
  have hnz : ∀ i, ‖T'.zc i t‖ = ‖T'.xiN i t‖ := by
    intro i
    unfold TowerData.zc
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hre, hnz, hnz]
  unfold unitVec TowerData.xi
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hN j), abs_of_pos (hN (j + 1))]
  simp only [conj_trivial]
  have hn0 := (norm_pos_iff.2 (hxiNne j hj.le)).ne'
  have hn1 := (norm_pos_iff.2 (hxiNne (j + 1) hj)).ne'
  have hN0 := (hN j).ne'; have hN1 := (hN (j + 1)).ne'
  field_simp

set_option maxHeartbeats 800000 in
-- 310417 heartbeats: 32 `omega`, 13 `linarith`, 3 `norm_num`; 178-line proof, 18-line statement
/-- On the free window the stirrer turns at speed at most `0.02`. -/
theorem chain_drive_classfacts_aux_rate_window0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hdress : (T'.manStart (k + 1) ≤ ts → ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))))
    (t : ℝ) (ht : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))))
    (hd : deriv T'.ψ t = -(T'.Strue k t)) :
    |deriv T'.ψ t| ≤ 0.02 := by
  obtain ⟨hκ, hk, htk, ht0D, htks, htst, htInk1, htInk, htkm1, hlay, hsumσ, -, hψk,
      hψ0, hσpos, -, hAflat0⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hθb, hfrak, hold, -, hsum⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have htts : t ≤ ts := ht.2.trans (min_le_left _ _)
  obtain ⟨hSCt, hPDEt, hSJt⟩ := hrec t ⟨ht.1, htts⟩
  obtain ⟨-, hvert, hy, -, -, -, hErr, ⟨hΩlever, -⟩, hΩold, hτlev, -, -, -, -⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦ by
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (hij.trans hjk) hjk hij
  have htk_le : T'.t k ≤ t := by rw [htk]; exact ht.1
  have hS := WindowKit.Strue_eq_of_xiN_eq_smul T' k t _ hy.ne' hvert
  have hhold : ((T'.Dlt k t) (e 0)) 1 = 0 := by rw [hS] at hd; linarith
  obtain ⟨-, -, -, -, hm10⟩ := WindowKit.child_sweep_band_aux_DM_entries T' k t
  have hsplit : ((T'.Dlt k t) (e 0)) 1 = (TowerEstimates.TowerData.DM T' k t (e 0)) 1 +
      ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 0)) 1 := by norm_num
  have hψ : deriv T'.ψ t = -(∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 0 ^ 2) -
      ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 0)) 1 := by linarith
  have hE :=
    (abs_apply_e_le_opNorm (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) 1 0).trans hErr
  have hErr_abs := chain_drive_classfacts_aux_err0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec
  have ha6 : ∀ i ≤ k, 0 ≤ T.frakA i ^ (-(1 / 6 : ℝ)) := fun i hi ↦
    Real.rpow_nonneg (by linarith [(hfrak i hi).1]) _
  have hsumk : (∑ i ∈ Finset.range k, T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
    refine le_trans ?_ hsum
    rw [Finset.sum_range_succ]
    linarith [ha6 k le_rfl]
  obtain ⟨hN, -, hxiNne, hunit, htrig⟩ := xi_ne_zero_and_unitVec_eq_trig NStar Cg Cε Nrow Kexp T
    k βnext hD c T' t₁ hrun ts hts hrec t ⟨ht.1, htts⟩
  have hterm : ∀ i < k, T'.sigmaFlat i * (unitVec (T'.xi i t)) 0 ^ 2 ≤
      0.02 * T.frakA i ^ (-(1 / 6 : ℝ)) + 0.02 * T.frakA (min (i + 1) k) ^ (-(1 / 6 : ℝ)) := by
    intro i hi
    have hσ0 : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
    have ha' := ha6 (min (i + 1) k) (min_le_right _ _)
    have hai := ha6 i hi.le
    rw [(htrig i hi.le).2, neg_sq]
    obtain ⟨hp0, hp1, hpp⟩ := hold i hi
    have hsinsq : ∀ x : ℝ, Real.sin x ^ 2 ≤ x ^ 2 := fun x ↦ by
      rw [← sq_abs (Real.sin x), ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
    by_cases hcase : 1 ≤ i ∨ k = 1
    · have hτb : |T'.tauTilt i t| ≤ 0.312 * T'.psi0 (i + 1) := by
        rcases hcase with h1 | hk1'
        · by_cases hik : i + 2 ≤ k
          · have hAb := (hSCt.2.2.1 i h1 (by omega)).2 (by omega)
            have hti1 : T.t (i + 1) ≤ t := by
              rw [← (hlay (i + 1) (by omega)).2.2.1]
              exact (hmono _ _ (by omega) le_rfl).trans htk_le
            obtain ⟨hl, hu⟩ := hAb.tilt t ⟨hti1, le_rfl⟩
            rw [abs_of_nonneg hl]; exact hu
          · have hieq : i = k - 1 := by omega
            subst hieq
            have hWB : T'.WindowsBcore (k - 1) (T'.tIn (k - 1)) t := hSCt.2.1 (k - 1) (by omega)
            have htIn_le : T'.tIn (k - 1) ≤ t := by
              change T'.t (k - 1 - 1) ≤ t; exact (hmono _ _ (by omega) le_rfl).trans htk_le
            have hu := hWB.tilt t ⟨htIn_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
            rw [hk1] at hu ⊢
            rw [abs_of_nonneg hτlev.1]; exact hu
        · subst hk1'
          have hi0 : i = 0 := by omega
          subst hi0
          have hWB : T'.WindowsBcore 0 (T'.tIn 0) t := hSCt.2.1 0 (by omega)
          have hu :=
            hWB.tilt t
                ⟨by change T'.t (0 - 1) ≤
                     t; exact (hmono _ _ (by omega) le_rfl).trans htk_le, le_rfl⟩
            htk_le
          rw [abs_of_nonneg hτlev.1]; exact hu
      have h1 : Real.sin (T'.tauTilt i t) ^ 2 ≤ (0.312 * T'.psi0 (i + 1)) ^ 2 :=
        (hsinsq _).trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτb 2)
      calc T'.sigmaFlat i * Real.sin (T'.tauTilt i t) ^ 2 ≤
            T'.sigmaFlat i * (0.312 * T'.psi0 (i + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 hσ0
        _ = 0.097344 * (T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2) := by ring
        _ ≤ 0.097344 * (0.1014 * T.frakA i ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpp (by norm_num)
        _ ≤ 0.02 * T.frakA i ^ (-(1 / 6 : ℝ)) + 0.02 * T.frakA (min (i + 1) k) ^
            (-(1 / 6 : ℝ)) := by linarith
    · push Not at hcase
      obtain ⟨hi0, hk2⟩ := hcase
      have hi0' : i = 0 := by omega
      subst hi0'
      have hk2' : 2 ≤ k := by omega
      have hmin : min (0 + 1) k = 1 := by rw [Nat.zero_add]; exact min_eq_left (by omega)
      rw [hmin]
      have hW0 : T'.WindowsB 0 (T'.tIn 0) t := hSCt.1 0 (by omega)
      have ht1 : T'.t (0 + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
      have hδ :=
        hW0.angle t
            ⟨by change T'.t (0 - 1) ≤
                 t; exact (hmono _ _ (by omega) le_rfl).trans htk_le, le_rfl⟩ ht1
      have h1lt : 1 < k := by omega
      have hv0u := hunit 0 (by omega)
      have hv1u := hunit 1 h1lt.le
      have hAb1 := (hSCt.2.2.1 1 le_rfl (by omega)).2 (by omega)
      have ht2 : T.t (1 + 1) ≤ t := by
        rw [← (hlay 2 hk2').2.2.1]; exact (hmono _ _ (by omega) le_rfl).trans htk_le
      obtain ⟨hτ1l, hτ1u⟩ := hAb1.tilt t ⟨ht2, le_rfl⟩
      have hcosδ := cos_delta_eq_inner_unitVec T' k t hN hxiNne 0 (by omega)
      have hfan :=
        (chain_drive_classfacts_aux_fan (unitVec (T'.xi 0 t))
            (unitVec (T'.xi 1 t)) hv0u hv1u _ hcosδ).1
      have hv10 : (unitVec (T'.xi 1 t)) 0 ^ 2 ≤ (0.312 * T'.psi0 2) ^ 2 := by
        rw [(htrig 1 h1lt.le).2, neg_sq]
        refine (hsinsq _).trans ?_
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_of_nonneg hτ1l]; exact hτ1u
      obtain ⟨hδl, hδu⟩ := hδ
      rw [Nat.zero_add] at hδl hδu
      have hδsq : T'.delta 0 t ^ 2 ≤ (0.312 * T'.psi0 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hδu 2
      have hv00 : Real.sin (T'.tauTilt 0 t) ^ 2 ≤ 2 * (0.312 * T'.psi0 2) ^ 2 +
          2 * (0.312 * T'.psi0 1) ^ 2 := by
        have h := (htrig 0 (by omega)).2
        have hsq : (unitVec (T'.xi 0 t)) 0 ^ 2 = Real.sin (T'.tauTilt 0 t) ^ 2 := by rw [h, neg_sq]
        rw [← hsq]
        nlinarith [sq_nonneg ((unitVec (T'.xi 0 t)) 0 - (unitVec (T'.xi 1 t)) 0 -
            (unitVec (T'.xi 1 t)) 0),
          sq_nonneg ((unitVec (T'.xi 0 t)) 0 - 2 * (unitVec (T'.xi 1 t)) 0)]
      have hσ01 : T'.sigmaFlat 0 ≤ T'.sigmaFlat 1 := by
        rw [(hfrak 0 (by omega)).2.1, (hfrak 1 (by omega)).2.1]
        refine Real.sqrt_le_sqrt ?_
        have := (hfrak 1 (by omega)).2.2 le_rfl
        rw [Nat.sub_self] at this; linarith [(hfrak 0 (by omega)).1]
      obtain ⟨-, -, hpp1⟩ := hold 1 h1lt
      obtain ⟨-, -, _⟩ := hold 0 (by omega)
      calc T'.sigmaFlat 0 * Real.sin (T'.tauTilt 0 t) ^ 2
          ≤ T'.sigmaFlat 0 * (2 * (0.312 * T'.psi0 2) ^ 2 + 2 * (0.312 * T'.psi0 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hv00 hσ0
        _ = 0.194688 * (T'.sigmaFlat 0 * T'.psi0 2 ^ 2) +
            0.194688 * (T'.sigmaFlat 0 * T'.psi0 1 ^ 2) := by ring
        _ ≤ 0.194688 * (T'.sigmaFlat 1 * T'.psi0 2 ^ 2) +
            0.194688 * (T'.sigmaFlat 0 * T'.psi0 1 ^ 2) := by
            have := mul_le_mul_of_nonneg_right hσ01 (sq_nonneg (T'.psi0 2)); linarith
        _ ≤ 0.194688 * (0.1014 * T.frakA 1 ^ (-(1 / 6 : ℝ))) +
            0.194688 * (0.1014 * T.frakA 0 ^ (-(1 / 6 : ℝ))) := by
            linarith
        _ ≤ 0.02 * T.frakA 0 ^ (-(1 / 6 : ℝ)) + 0.02 * T.frakA 1 ^ (-(1 / 6 : ℝ)) := by
            linarith [ha6 0 (by omega), ha6 1 (by omega)]
  have hΩall : ∀ i < k, |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i := by
    intro i hi
    by_cases h : i + 2 ≤ k
    · exact hΩold i h
    · have : i = k - 1 := by omega
      subst this; exact hΩlever
  have hmain : |∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 0 ^ 2| ≤ 0.0160 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i' ∈ Finset.range k, |T'.Omega i' t * (unitVec (T'.xi i' t)) 0 ^ 2| ≤
        2.64 * (0.02 * T.frakA i' ^ (-(1 / 6 : ℝ)) +
          0.02 * T.frakA (min (i' + 1) k) ^ (-(1 / 6 : ℝ))) := by
      intro i' hi'
      have hi := Finset.mem_range.1 hi'
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((unitVec (T'.xi i' t)) 0))]
      calc |T'.Omega i' t| * (unitVec (T'.xi i' t)) 0 ^ 2 ≤
            (2.64 * T'.sigmaFlat i') * (unitVec (T'.xi i' t)) 0 ^ 2 :=
            mul_le_mul_of_nonneg_right (hΩall i' hi) (sq_nonneg _)
        _ = 2.64 * (T'.sigmaFlat i' * (unitVec (T'.xi i' t)) 0 ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hterm i' hi) (by norm_num)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift : (∑ i' ∈ Finset.range k, T.frakA (min (i' + 1) k) ^ (-(1 / 6 : ℝ))) ≤
        ∑ i' ∈ Finset.range (k + 1), T.frakA i' ^ (-(1 / 6 : ℝ)) := by
      have heq : ∀ i' ∈ Finset.range k, T.frakA (min (i' + 1) k) ^ (-(1 / 6 : ℝ)) =
          T.frakA (i' + 1) ^ (-(1 / 6 : ℝ)) := by
        intro i' hi'; rw [min_eq_left (by have := Finset.mem_range.1 hi'; omega)]
      rw [Finset.sum_congr rfl heq, Finset.sum_range_succ']
      linarith [ha6 0 (Nat.zero_le _)]
    linarith [hsumk, hshift, hsum]
  rw [hψ]
  obtain ⟨e1, e2⟩ := abs_le.1 hE
  obtain ⟨m1, m2⟩ := abs_le.1 hmain
  rw [abs_le]; constructor <;> linarith

/-- Identities for perpendiculars and unit vectors near `e_1`. -/
theorem chain_drive_classfacts_aux_perp (a b : R2) :
    inner ℝ a (perp b) = -(inner ℝ (perp a) b) ∧ inner ℝ b (perp b) = 0 ∧
    (‖a‖ = 1 → ‖a - e 1‖ ^ 2 = 2 - 2 * a 1) ∧ inner ℝ a (perp b) ^ 2 ≤ ‖a - b‖ ^ 2 * ‖b‖ ^ 2 := by
  have h1 : inner ℝ a (perp b) = -(a 0 * b 1) + a 1 * b 0 := by
    rw [inner_coord]; simp [perp, e]
  have h2 : inner ℝ (perp a) b = -(a 1 * b 0) + a 0 * b 1 := by
    rw [inner_coord]; simp [perp, e]
  have h3 : inner ℝ b (perp b) = 0 := by
    rw [inner_coord]; simp only [perp, e]; simp; ring
  have hna := (WindowKit.child_sweep_band_aux_frame a).2.2.2.2
  have hnb := (WindowKit.child_sweep_band_aux_frame b).2.2.2.2
  have hnab := (WindowKit.child_sweep_band_aux_frame (a - b)).2.2.2.2
  simp only [PiLp.sub_apply] at hnab
  refine ⟨by rw [h1, h2]; ring, h3, fun ha ↦ ?_, ?_⟩
  · have hne := (WindowKit.child_sweep_band_aux_frame (a - e 1)).2.2.2.2
    simp only [PiLp.sub_apply] at hne
    rw [hne]; rw [ha] at hna; simp [e]; nlinarith
  · rw [h1, hnab, hnb]
    nlinarith [sq_nonneg ((a 0 - b 0) * b 0 + (a 1 - b 1) * b 1)]

/-- The unit wave vectors of the layers in terms of their tilts, and their distance from `e_1`. -/
theorem chain_drive_classfacts_aux_units {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (htI : t ∈ Icc (T.t k) ts) :
    (∀ i, 0 < T'.N i) ∧ (∀ i ≤ k, T'.xi i t ≠ 0) ∧ (∀ i ≤ k, T'.xiN i t ≠ 0) ∧
    (∀ i ≤ k, ‖unitVec (T'.xi i t)‖ = 1) ∧
    (∀ i ≤ k, (unitVec (T'.xi i t)) 1 = Real.cos (T'.tauTilt i t) ∧ (unitVec (T'.xi i t)) 0 =
      -Real.sin (T'.tauTilt i t)) ∧
    (∀ i ≤ k, ‖unitVec (T'.xi i t) - e 1‖ ^ 2 ≤ T'.tauTilt i t ^ 2) := by
  obtain ⟨hN, hxine, hxiNne, hunit, htrig⟩ := xi_ne_zero_and_unitVec_eq_trig NStar Cg Cε Nrow
    Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  refine ⟨hN, hxine, hxiNne, hunit, htrig, fun i hi ↦ ?_⟩
  rw [(chain_drive_classfacts_aux_perp (unitVec (T'.xi i t)) (unitVec (T'.xi i t))).2.2.1
      (hunit i hi),
    (htrig i hi).1]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := T'.tauTilt i t)]

/-- The strain rate `Strue k` written with the deviation of the background gradient from the model
gradient. -/
private theorem chain_drive_classfacts_aux_Sform {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (htI : t ∈ Icc (T.t k) ts) :
    T'.Strue k t = (∑ i' ∈ Finset.range k,
      T'.Omega i' t * inner ℝ (T'.xiN k t) (perp (unitVec (T'.xi i' t))) ^ 2 -
      inner ℝ (T'.xiN k t)
        ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp (T'.xiN k t)))) /
        ‖T'.xiN k t‖ ^ 2 ∧
    (∀ v : R2, ‖v‖ = 1 → inner ℝ (T'.xiN k t) (perp v) ^ 2 / ‖T'.xiN k t‖ ^ 2 ≤
      ‖unitVec (T'.xi k t) - v‖ ^ 2) ∧
    0 < ‖T'.xiN k t‖ := by
  obtain ⟨hN, hxine, hxiNne, hunit, _, _⟩ :=
    chain_drive_classfacts_aux_units NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec t htI
  set n : R2 := T'.xiN k t with hn
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 (hxiNne k le_rfl)
  have hPi : ∀ v : R2, inner ℝ n ((ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) (perp n)) =
      -(inner ℝ n (perp v)) ^ 2 := by
    intro v
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
      (chain_drive_classfacts_aux_perp v n).1]
    have : inner ℝ (perp v) n = inner ℝ n (perp v) := real_inner_comm _ _
    rw [this]; ring
  have hclassM : inner ℝ n ((TowerEstimates.TowerData.DM T' k t - deriv T'.ψ t • Jop) (perp n)) =
      -∑ i' ∈ Finset.range k, T'.Omega i' t * inner ℝ n (perp (unitVec (T'.xi i' t))) ^ 2 := by
    simp only [TowerEstimates.TowerData.DM, classMGradient, TowerEstimates.TowerData.OmegaS,
        add_sub_cancel_left,
      sum_apply, smul_apply, inner_sum, real_inner_smul_right, hPi]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS : T'.Strue k t = (∑ i' ∈ Finset.range k,
      T'.Omega i' t * inner ℝ n (perp (unitVec (T'.xi i' t))) ^ 2 -
      inner ℝ n ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp n))) / ‖n‖ ^ 2 := by
    unfold TowerData.Strue
    rw [← hn]
    have : (T'.Dlt k t) (perp n) - deriv T'.ψ t • perp (perp n) =
        (TowerEstimates.TowerData.DM T' k t - deriv T'.ψ t • Jop) (perp n) +
          (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp n) := by
      have hJ : Jop (perp n) = perp (perp n) := by
        ext j; fin_cases j <;> simp [Jop, perp, e, EuclideanSpace.inner_single_left]
      simp only [sub_apply, smul_apply, hJ]; abel
    rw [this, inner_add_right, hclassM]
    ring
  have hnhat : ∀ v : R2, ‖v‖ = 1 → inner ℝ n (perp v) ^ 2 / ‖n‖ ^ 2 ≤
      ‖unitVec (T'.xi k t) - v‖ ^ 2 := by
    intro v hv
    have hc : 0 < T'.N k / ‖T'.xi k t‖ := div_pos (hN k) (norm_pos_iff.2 (hxine k le_rfl))
    have hu : unitVec (T'.xi k t) = (T'.N k / ‖T'.xi k t‖) • n := by
      unfold unitVec TowerData.xi; rw [smul_smul, hn]; congr 1; field_simp
    have hun : ‖unitVec (T'.xi k t)‖ = 1 := hunit k le_rfl
    have hc' : T'.N k / ‖T'.xi k t‖ = 1 / ‖n‖ := by
      have : ‖unitVec (T'.xi k t)‖ = (T'.N k / ‖T'.xi k t‖) * ‖n‖ := by
        rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      rw [hun] at this
      rw [eq_div_iff hnpos.ne']; linarith
    have h4 := (chain_drive_classfacts_aux_perp (unitVec (T'.xi k t)) v).2.2.2
    rw [hv, one_pow, mul_one, hu, inner_smul_left, hc'] at h4
    simp only [conj_trivial] at h4
    rw [div_le_iff₀ (by positivity)]
    calc inner ℝ n (perp v) ^ 2 = (1 / ‖n‖ * inner ℝ n (perp v)) ^ 2 * ‖n‖ ^ 2 := by field_simp
      _ ≤ ‖(1 / ‖n‖) • n - v‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = ‖unitVec (T'.xi k t) - v‖ ^ 2 * ‖n‖ ^ 2 := by rw [hu, hc']
  exact ⟨hS, hnhat, hnpos⟩

/-- Consecutive unit wave vectors are within `0.312 psi0 (j + 1)` of each other. -/
theorem chain_drive_classfacts_aux_fanstep {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (htI : t ∈ Icc (T.t k) ts) :
    ∀ j < k, ‖unitVec (T'.xi j t) - unitVec (T'.xi (j + 1) t)‖ ^ 2 ≤
      (0.312 * T'.psi0 (j + 1)) ^ 2 := by
  obtain ⟨_, _, htk, _, _, _, _, _, _, hlay, _, -, _, _, _, -, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨_, _, hold, _, _⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hSCt, _, _⟩ := hrec t htI
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦ by
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (hij.trans hjk) hjk hij
  have htk_le : T'.t k ≤ t := by rw [htk]; exact htI.1
  obtain ⟨hN, _, hxiNne, hunit, _, _⟩ :=
    chain_drive_classfacts_aux_units NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec t htI
  have hcosδ := cos_delta_eq_inner_unitVec T' k t hN hxiNne
  intro j hj
  have hjt : T'.t (j + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
  have htInj : T'.tIn j ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
  have hW : T'.WindowsBcore j (T'.tIn j) t :=
    if hj2 : j + 2 ≤ k then (hSCt.1 j hj2).toWindowsBcore else hSCt.2.1 j (by omega)
  obtain ⟨h1, h2⟩ := hW.angle t ⟨htInj, le_rfl⟩ hjt
  have hp := (hold j hj).1
  exact (chain_drive_classfacts_aux_fan _ _ (hunit j hj.le) (hunit (j + 1) hj) _
    (hcosδ j hj)).2.trans (pow_le_pow_left₀ (by nlinarith) h2 2)

set_option maxHeartbeats 800000 in
-- 319345 heartbeats: 26 `omega`, 19 `linarith`, 6 `positivity`; 300-line proof, 17-line statement
/-- During the manoeuvre the stirrer turns at speed at most `0.1`. -/
private theorem chain_drive_classfacts_aux_rate_man {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hdress : (T'.manStart (k + 1) ≤ ts → ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))))
    (t : ℝ) (ht : t ∈ Ioo (T'.manStart (k + 1)) ts) : |deriv T'.ψ t| ≤ 0.1 := by
  obtain ⟨hκ, hk, htk, ht0D, _, htst, _, _, _, hlay, hsumσ, -, _, hψ0, hσpos, -, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨_, hfrak, hold, hnew, hsum⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hms : T'.manStart (k + 1) ≤ ts := ht.1.le.trans ht.2.le
  obtain ⟨_, hψ1, hϖψ, _⟩ := hnew hms
  have htI : t ∈ Icc (T.t k) ts := ⟨ht0D.le.trans ht.1.le, ht.2.le⟩
  obtain ⟨hSCt, _, hSJt⟩ := hrec t htI
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦ by
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (hij.trans hjk) hjk hij
  have htk_le : T'.t k ≤ t := by rw [htk]; exact htI.1
  have hAms_pos : 0 < T'.Agrad k (T'.manStart (k + 1)) := by
    obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
    have hAm := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    rw [le_div_iff₀ (hlay k le_rfl).1] at hAm
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay k le_rfl).1) hAm
  have hϖ : 0 < T'.varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ hAms_pos))
  obtain ⟨ψref, pe, _, hlaw, hdec, _, hpe', _⟩ := hdress hms
  have hslow_mem : T'.slow k t ∈ Icc 0 (T'.slow k ts) :=
    chain_drive_classfacts_aux_slow T' k hϖ t ts ht.1.le ht.2.le
  obtain ⟨hped, hpeb⟩ := hpe' (T'.slow k t) hslow_mem
  have hslowd : HasDerivAt (T'.slow k) (T'.varpiS k) t := by
    unfold TowerData.slow
    have h : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) = T'.varpiS k := rfl
    have := ((hasDerivAt_id t).sub_const (T'.manStart (k + 1))).const_mul (T'.varpiS k)
    rw [h]; simpa using this
  have hcomp : HasDerivAt (fun u ↦ pe (T'.slow k u)) (deriv pe (T'.slow k t) * T'.varpiS k) t :=
    hped.hasDerivAt.comp t hslowd
  have href : HasDerivAt ψref (-(T'.Strue k t)) t :=
    (hlaw t ⟨ht.1.le, ht.2.le.trans htst⟩).hasDerivAt (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 htst))
  have hψd : HasDerivAt T'.ψ (-(T'.Strue k t) + deriv pe (T'.slow k t) * T'.varpiS k) t := by
    refine (href.add hcomp).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact hdec u hu
  rw [hψd.deriv]
  have hfrk : (1e15 : ℝ) ≤ T.frakA k := by
    have hprev := (hfrak (k - 1) (Nat.sub_le k 1)).1
    have hgrowth := (hfrak k le_rfl).2.2 hk
    calc
      (1e15 : ℝ) = 1e10 * 1e5 := by norm_num
      _ ≤ 1e10 * T.frakA (k - 1) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ ≤ T.frakA k := hgrowth
  have hak6 : T.frakA k ^ (-(1 / 6 : ℝ)) ≤ 3.17e-3 := by
    have h1 : T.frakA k ^ (-(1 / 6 : ℝ)) ≤ (1e15 : ℝ) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hfrk (by norm_num)
    have hnum : (1e15 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 3.17e-3 := by cega
    exact h1.trans hnum
  have hE : |deriv pe (T'.slow k t) * T'.varpiS k| ≤ 0.0172 := by
    rw [abs_mul, abs_of_pos hϖ]
    unfold TowerData.varpiS
    calc |deriv pe (T'.slow k t)| * (T'.psi0 (k + 1) *
        Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))))
        ≤ (50 * T'.psi0 (k + 1)) *
          (T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))) :=
          mul_le_mul_of_nonneg_right hpeb (by positivity)
      _ = 50 * (Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2) := by ring
      _ ≤ 50 * (0.1085 * T.frakA k ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left hϖψ (by norm_num)
      _ ≤ 0.0172 := by linarith [hak6]
  obtain ⟨_, _, _, hunit, _, hdist⟩ :=
    chain_drive_classfacts_aux_units NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec t htI
  obtain ⟨hS, hnhat, hnpos⟩ :=
    chain_drive_classfacts_aux_Sform NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec t htI
  set n : R2 := T'.xiN k t
  have hErr :=
    (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) k t
      (fun i' hi' ↦ hSJt i' hi'.le)).1
  have hfanb := chain_drive_classfacts_aux_fanstep NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec t htI
  have hτk :=
    ((chain_drive_classfacts_aux_excursion NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
        hrec hdress (fun _ ↦ hϖ)) t htI).2 ht.1.le
  have hτk2 : T'.tauTilt k t ^ 2 ≤ (1.35 * T'.psi0 (k + 1)) ^ 2 := pow_le_pow_left₀ hτk.1 hτk.2 2
  have hnk : ‖unitVec (T'.xi k t) - e 1‖ ^ 2 ≤ (1.35 * T'.psi0 (k + 1)) ^ 2 :=
    (hdist k le_rfl).trans hτk2
  have ha6 : ∀ i ≤ k, 0 ≤ T.frakA i ^ (-(1 / 6 : ℝ)) := fun i hi ↦
    Real.rpow_nonneg (by linarith [(hfrak i hi).1]) _
  have hσkψ : T'.sigmaFlat (k - 1) * (1.35 * T'.psi0 (k + 1)) ^ 2 ≤
      0.2 * T.frakA k ^ (-(1 / 6 : ℝ)) := by
    have hσle : T'.sigmaFlat (k - 1) ≤ Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := by
      rw [(hfrak (k - 1) (by omega)).2.1]
      refine Real.sqrt_le_sqrt ?_
      obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
      have hAm := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
      rw [le_div_iff₀ (hlay k le_rfl).1, (hlay k le_rfl).2.1] at hAm
      have hg := (hfrak k le_rfl).2.2 hk
      have he : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
        have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
      have hfr : T.frakA k = κ * T.Aflat k := rfl
      have h1 := (hfrak (k - 1) (by omega)).1
      have h2 := mul_le_mul_of_nonneg_left hAm hκ.le
      have hfk0 : (0 : ℝ) ≤ κ * T.Aflat k := by rw [← hfr]; linarith
      have h3 := mul_le_mul_of_nonneg_right he hfk0
      linarith
    calc T'.sigmaFlat (k - 1) * (1.35 * T'.psi0 (k + 1)) ^ 2
        ≤ Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * (1.35 * T'.psi0 (k + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hσle (sq_nonneg _)
      _ = 1.8225 * (Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2) := by
        ring
      _ ≤ 1.8225 * (0.1085 * T.frakA k ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hϖψ (by norm_num)
      _ ≤ 0.2 * T.frakA k ^ (-(1 / 6 : ℝ)) := by linarith [ha6 k le_rfl]
  have hsumσk : ∑ i ∈ Finset.range k, T'.sigmaFlat i ≤ 1.00002 * T'.sigmaFlat (k - 1) := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    conv_lhs => rw [← hk1]
    rw [Finset.sum_range_succ]; linarith
  have hnorm_le : ∀ (u : R2) (c : ℝ), 0 ≤ c → ‖u‖ ^ 2 ≤ c ^ 2 → ‖u‖ ≤ c := fun u c hc h ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 h
  have hψpos1 : ∀ i < k, 0 ≤ 0.312 * T'.psi0 (i + 1) := fun i hi ↦ by
    have := (hold i hi).1; positivity
  have hvi' : ∀ i, 1 ≤ i → i < k → ‖unitVec (T'.xi i t) - e 1‖ ≤ 0.312 * T'.psi0 (i + 1) := by
    intro i h1 hi
    have hAb := (hSCt.2.2.1 i h1 hi.le).2 (by omega)
    have hti1 : T.t (i + 1) ≤ t := by
      rw [← (hlay (i + 1) (by omega)).2.2.1]; exact (hmono _ _ (by omega) le_rfl).trans htk_le
    obtain ⟨hl, hu⟩ := hAb.tilt t ⟨hti1, le_rfl⟩
    refine hnorm_le _ _ (hψpos1 i hi) ((hdist i hi.le).trans ?_)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg hl]; exact hu) 2
  set A := (1.35 * T'.psi0 (k + 1)) ^ 2 with hA
  set Bf : ℕ → ℝ := fun j ↦ (0.312 * T'.psi0 (j + 1)) ^ 2 with hBf
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hnvi : ∀ i < k, ‖unitVec (T'.xi k t) - unitVec (T'.xi i t)‖ ^ 2 ≤
      3 * A + 3 * Bf i + 3 * Bf (min (i + 1) (k - 1)) := by
    intro i hi
    have hBi : 0 ≤ Bf i := sq_nonneg _
    have hBm : 0 ≤ Bf (min (i + 1) (k - 1)) := sq_nonneg _
    have hA0 : 0 ≤ A := sq_nonneg _
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rcases Nat.lt_or_ge k 2 with hk1 | hk2
      · have hkeq : k = 1 := by omega
        have h := hfanb 0 hi
        rw [Nat.zero_add] at h
        have hmin : min (0 + 1) (k - 1) = 0 := by rw [hkeq]; rfl
        rw [hmin]
        have hk' : unitVec (T'.xi k t) = unitVec (T'.xi 1 t) := by rw [hkeq]
        rw [hk', norm_sub_rev]
        have : Bf 0 = (0.312 * T'.psi0 (0 + 1)) ^ 2 := rfl
        linarith [h]
      · have h1lt : 1 < k := by omega
        have hmin : min (0 + 1) (k - 1) = 1 := min_eq_left (by omega)
        rw [hmin]
        have hf := hfanb 0 hi
        rw [Nat.zero_add] at hf
        have hf' : ‖unitVec (T'.xi 0 t) - unitVec (T'.xi 1 t)‖ ≤ 0.312 * T'.psi0 1 :=
          hnorm_le _ _ (hψpos1 0 hi) hf
        have hv1 := hvi' 1 le_rfl h1lt
        have htri : ‖unitVec (T'.xi k t) - unitVec (T'.xi 0 t)‖ ≤
            ‖unitVec (T'.xi k t) - e 1‖ + ‖unitVec (T'.xi 1 t) - e 1‖ + ‖unitVec (T'.xi 0 t) -
              unitVec (T'.xi 1 t)‖ := by
          rw [norm_sub_rev (unitVec (T'.xi 1 t)), norm_sub_rev (unitVec (T'.xi 0 t))]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (unitVec (T'.xi 1 t)) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (e 1) _) le_rfl)
        have hb := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq3 _ _ _)
        have e1 : ‖unitVec (T'.xi k t) - e 1‖ ^ 2 ≤ A := hnk
        have e2 : ‖unitVec (T'.xi 1 t) - e 1‖ ^ 2 ≤ Bf 1 := pow_le_pow_left₀ (norm_nonneg _) hv1 2
        have e3 : ‖unitVec (T'.xi 0 t) - unitVec (T'.xi 1 t)‖ ^ 2 ≤ Bf 0 :=
          pow_le_pow_left₀ (norm_nonneg _) hf' 2
        linarith
    · have hv := hvi' i hipos hi
      have htri : ‖unitVec (T'.xi k t) - unitVec (T'.xi i t)‖ ≤
          ‖unitVec (T'.xi k t) - e 1‖ + ‖unitVec (T'.xi i t) - e 1‖ + 0 := by
        rw [add_zero, norm_sub_rev (unitVec (T'.xi i t))]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hb := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq3 _ _ _)
      have e1 : ‖unitVec (T'.xi k t) - e 1‖ ^ 2 ≤ A := hnk
      have e2 : ‖unitVec (T'.xi i t) - e 1‖ ^ 2 ≤ Bf i := pow_le_pow_left₀ (norm_nonneg _) hv 2
      linarith
  have hσmono : ∀ i j, i ≤ j → j ≤ k → T'.sigmaFlat i ≤ T'.sigmaFlat j := by
    intro i j hij hjk
    rw [(hfrak i (hij.trans hjk)).2.1, (hfrak j hjk).2.1]
    refine Real.sqrt_le_sqrt ?_
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j' ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · have h1 := ih (by omega) (by omega)
        have h2 := (hfrak (j' + 1) hjk).2.2 (by omega)
        rw [Nat.add_sub_cancel] at h2
        have h3 := (hfrak j' (by omega)).1
        nlinarith
  have hB : ∀ i j, i ≤ j → j < k → T'.sigmaFlat i * Bf j ≤
      0.00988 * T.frakA j ^ (-(1 / 6 : ℝ)) := by
    intro i j hij hj
    have hpp := (hold j hj).2.2
    calc T'.sigmaFlat i * Bf j ≤
          T'.sigmaFlat j * Bf j := mul_le_mul_of_nonneg_right (hσmono i j hij hj.le) (sq_nonneg _)
      _ = 0.097344 * (T'.sigmaFlat j * T'.psi0 (j + 1) ^ 2) := by rw [hBf]; ring
      _ ≤ 0.097344 * (0.1014 * T.frakA j ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpp (by norm_num)
      _ ≤ 0.00988 * T.frakA j ^ (-(1 / 6 : ℝ)) := by linarith [ha6 j hj.le]
  have hsumk : (∑ i ∈ Finset.range k, T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
    refine le_trans ?_ hsum
    rw [Finset.sum_range_succ]
    linarith [ha6 k le_rfl]
  have hΩall : ∀ i < k, |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i := by
    intro i hi
    have hti1 : T'.t (i + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
    have htIni : T'.tIn i ≤ T'.t (i + 1) := by
      change T'.t (i - 1) ≤ _; exact hmono _ _ (by omega) (by omega)
    have hW : T'.WindowsBcore i (T'.tIn i) t :=
      if h : i + 2 ≤ k then (hSCt.1 i h).toWindowsBcore else hSCt.2.1 i (by omega)
    exact (WindowKit.child_sweep_band_aux_Omega T' hκ i t (hlay i (by omega)).1
      (hW.clock t ⟨htIni.trans hti1, le_rfl⟩ hti1)
      (hW.grad (T'.t (i + 1)) ⟨htIni, hti1⟩ (hmono _ _ (by omega) (by omega)))).1
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hshift : (∑ i ∈ Finset.range k, T.frakA (min (i + 1) (k - 1)) ^ (-(1 / 6 : ℝ))) ≤ 0.302 := by
    have hsplit : (∑ i ∈ Finset.range k, T.frakA (min (i + 1) (k - 1)) ^ (-(1 / 6 : ℝ))) =
        (∑ i ∈ Finset.range (k - 1), T.frakA (i + 1) ^ (-(1 / 6 : ℝ))) +
          T.frakA (k - 1) ^ (-(1 / 6 : ℝ)) := by
      conv_lhs => rw [← hk1]
      rw [Finset.sum_range_succ, min_eq_right (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [min_eq_left (by have := Finset.mem_range.1 hi; omega)]
    have hle1 : (∑ i ∈ Finset.range (k - 1), T.frakA (i + 1) ^ (-(1 / 6 : ℝ))) ≤
        ∑ i ∈ Finset.range k, T.frakA i ^ (-(1 / 6 : ℝ)) := by
      conv_rhs => rw [← hk1]
      rw [Finset.sum_range_succ']
      linarith [ha6 0 (Nat.zero_le _)]
    have hle2 : T.frakA (k - 1) ^ (-(1 / 6 : ℝ)) ≤ 0.151 := by
      have := Finset.single_le_sum (f := fun i ↦ T.frakA i ^ (-(1 / 6 : ℝ))) (fun i hi ↦ ha6 i
        (by have := Finset.mem_range.1 hi; omega)) (Finset.mem_range.2 (show k - 1 < k by omega))
      exact this.trans hsumk
    rw [hsplit]; linarith
  have hclass : ∑ i ∈ Finset.range k, |T'.Omega i t| * ‖unitVec (T'.xi k t) -
      unitVec (T'.xi i t)‖ ^ 2 ≤ 0.05 := by
    have h1 : ∀ i ∈ Finset.range k, |T'.Omega i t| * ‖unitVec (T'.xi k t) -
        unitVec (T'.xi i t)‖ ^ 2 ≤
        7.92 * (T'.sigmaFlat i * A) + 0.0782496 * T.frakA i ^ (-(1 / 6 : ℝ)) +
          0.0782496 * T.frakA (min (i + 1) (k - 1)) ^ (-(1 / 6 : ℝ)) := by
      intro i hi'
      have hi := Finset.mem_range.1 hi'
      have hσ0 : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
      have hb1 := hB i i le_rfl hi
      have hb2 := hB i (min (i + 1) (k - 1)) (by omega) (by omega)
      calc |T'.Omega i t| * ‖unitVec (T'.xi k t) - unitVec (T'.xi i t)‖ ^ 2
          ≤ (2.64 * T'.sigmaFlat i) * (3 * A + 3 * Bf i + 3 * Bf (min (i + 1) (k - 1))) :=
            mul_le_mul (hΩall i hi) (hnvi i hi) (sq_nonneg _) (by positivity)
        _ = 7.92 * (T'.sigmaFlat i * A) + 7.92 * (T'.sigmaFlat i * Bf i) +
            7.92 * (T'.sigmaFlat i * Bf (min (i + 1) (k - 1))) := by ring
        _ ≤ _ := by linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum,
      ← Finset.sum_mul]
    have hsA : (∑ i ∈ Finset.range k, T'.sigmaFlat i) * A ≤ 0.00064 := by
      calc (∑ i ∈ Finset.range k, T'.sigmaFlat i) * A ≤ (1.00002 * T'.sigmaFlat (k - 1)) * A :=
            mul_le_mul_of_nonneg_right hsumσk (sq_nonneg _)
        _ = 1.00002 * (T'.sigmaFlat (k - 1) * (1.35 * T'.psi0 (k + 1)) ^ 2) := by rw [hA]; ring
        _ ≤ 1.00002 * (0.2 * T.frakA k ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hσkψ (by norm_num)
        _ ≤ 0.00064 := by linarith [hak6, ha6 k le_rfl]
    linarith
  have hErr_abs := chain_drive_classfacts_aux_err0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec
  have hSb : |T'.Strue k t| ≤ 0.051 := by
    rw [hS, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖n‖ ^ 2), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    have hsum1 : |∑ i' ∈ Finset.range k,
        T'.Omega i' t * inner ℝ n (perp (unitVec (T'.xi i' t))) ^ 2| ≤
        0.05 * ‖n‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i' ∈ Finset.range k,
          |T'.Omega i' t * inner ℝ n (perp (unitVec (T'.xi i' t))) ^ 2| ≤
          (|T'.Omega i' t| * ‖unitVec (T'.xi k t) - unitVec (T'.xi i' t)‖ ^ 2) * ‖n‖ ^ 2 := by
        intro i' hi'
        have hi := Finset.mem_range.1 hi'
        rw [abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ n (perp (unitVec (T'.xi i' t))))), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := hnhat (unitVec (T'.xi i' t)) (hunit i' hi.le)
        rwa [div_le_iff₀ (by positivity)] at this
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hclass (sq_nonneg _)
    have hsum2 : |inner ℝ n ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp n))| ≤
        5e-6 * ‖n‖ ^ 2 := by
      have hpn : ‖perp n‖ = ‖n‖ := by
        have a := (WindowKit.child_sweep_band_aux_frame (perp n)).2.2.2.2
        have b := (WindowKit.child_sweep_band_aux_frame n).2.2.2.2
        have hp0 : (perp n) 0 = -(n 1) := by simp [perp, e]
        have hp1 : (perp n) 1 = n 0 := by simp [perp, e]
        rw [hp0, hp1] at a
        have : ‖perp n‖ ^ 2 = ‖n‖ ^ 2 := by rw [a, b]; ring
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
      calc |inner ℝ n ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp n))|
          ≤ ‖n‖ * ‖(T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (perp n)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖n‖ * (‖T'.Dlt k t - TowerEstimates.TowerData.DM T' k t‖ * ‖perp n‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖n‖ * (5e-6 * ‖n‖) := by
            rw [hpn]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hErr.trans hErr_abs)
              (norm_nonneg _)) (norm_nonneg _)
        _ = 5e-6 * ‖n‖ ^ 2 := by ring
    linarith [hsum1, hsum2, sq_nonneg ‖n‖]
  obtain ⟨s1, s2⟩ := abs_le.1 hSb
  obtain ⟨e1, e2⟩ := abs_le.1 hE
  rw [abs_le]; constructor <;> linarith

/-- A bound on `(a, b)` passes to `[a, b]` by continuity. -/
theorem chain_drive_classfacts_aux_closure (f : ℝ → ℝ) (a b B : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, |f x| ≤ B) : ∀ x ∈ Icc a b, |f x| ≤ B := by
  have hZ : IsClosed {x ∈ Icc a b | |f x| ≤ B} :=
    (hf.abs).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := B))
  have hsub : Ioo a b ⊆ {x ∈ Icc a b | |f x| ≤ B} := fun x hx ↦ ⟨Ioo_subset_Icc_self hx, h x hx⟩
  have hcl := closure_minimal hsub hZ
  rw [closure_Ioo hab.ne] at hcl
  exact fun x hx ↦ (hcl hx).2

/-- The class facts of the drive up to `ts`: the parent's tilt and vorticity in their ranges, the
stirrer speed at most `1/2`, and differentiability at the ends. -/
theorem chain_drive_classfacts {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hdress : (T'.manStart (k + 1) ≤ ts → ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k ts), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) ts,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))))) :
    (∀ t' ∈ Icc (T.t k) ts, (t' ≤ T'.manStart (k + 1) → T'.tauTilt k t' = 0) ∧
      (T'.manStart (k + 1) ≤ t' → |T'.tauTilt k t'| ≤ 1.35 * T'.psi0 (k + 1))) ∧
    (∀ t' ∈ Icc (T.t k) ts, 0 ≤ T'.Omega k t' ∧ T'.Omega k t' ≤ 3.0 * T'.sigmaFlat k) ∧
    (∀ t' ∈ Icc (T.t k) ts, |deriv T'.ψ t'| ≤ 1 / 2) ∧
    (DifferentiableAt ℝ T'.ψ (T.t k) ∧ DifferentiableAt ℝ T'.ψ ts) := by
  obtain ⟨hκ, _, _, ht0D, htks, htst, -, -, -, hlay, -, -, -, hψ0, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hϖ : T'.manStart (k + 1) ≤ ts → 0 < T'.varpiS k := by
    intro hms
    unfold TowerData.varpiS
    obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
    have hAm := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    rw [le_div_iff₀ (hlay k le_rfl).1] at hAm
    exact mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ (lt_of_lt_of_le (mul_pos (Real.exp_pos _)
      (hlay k le_rfl).1) hAm)))
  have hexc := chain_drive_classfacts_aux_excursion NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hdress hϖ
  obtain ⟨hdiff, _, hcont⟩ :=
    chain_drive_classfacts_aux_diff NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
  refine ⟨fun t' ht' ↦ ⟨(hexc t' ht').1, fun hms ↦ ?_⟩,
      chain_drive_classfacts_aux_clock NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
      hrec hdress, ?_,
    hdiff (T.t k) ⟨le_rfl, htks⟩, hdiff ts ⟨htks, le_rfl⟩⟩
  · obtain ⟨h1, h2⟩ := (hexc t' ht').2 hms
    rw [abs_of_nonneg h1]; exact h2
  have hwin : ∀ t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), deriv T'.ψ t = -(T'.Strue k t) →
      |deriv T'.ψ t| ≤ 0.02 := fun t ht hd ↦
          chain_drive_classfacts_aux_rate_window0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
          hts hrec hdress t ht hd
  have hman : ∀ t ∈ Ioo (T'.manStart (k + 1)) ts, |deriv T'.ψ t| ≤ 0.1 :=
    fun t ht ↦ chain_drive_classfacts_aux_rate_man NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hdress t ht
  have hdk : deriv T'.ψ (T.t k) = -(T'.Strue k (T.t k)) := hrun.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hlawW := hrun.2.2.2.2.2.2.2.2.1
  have hdint : ∀ t ∈ Ioo (T.t k) (min ts (T'.manStart (k + 1))), deriv T'.ψ t =
      -(T'.Strue k t) := by
    intro t ht
    have ht1 : t < min t₁ (T'.manStart (k + 1)) := lt_of_lt_of_le ht.2 (min_le_min htst le_rfl)
    exact ((hlawW t ⟨ht.1.le, ht1.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht1)).deriv
  intro t' ht'
  have hB : (0.1 : ℝ) ≤ 1 / 2 := by norm_num
  rcases eq_or_lt_of_le htks with hdeg | hpos
  · have : t' = T.t k := le_antisymm (hdeg ▸ ht'.2) ht'.1
    rw [this]
    exact (hwin (T.t k) ⟨le_rfl, le_min htks ht0D.le⟩ hdk).trans (by norm_num)
  set m := min ts (T'.manStart (k + 1))
  have hm_gt : T.t k < m := lt_min hpos ht0D
  have h1 : ∀ x ∈ Icc (T.t k) m, |deriv T'.ψ x| ≤ 0.1 :=
    chain_drive_classfacts_aux_closure (deriv T'.ψ) (T.t k) m 0.1 hm_gt
      (hcont.mono (Icc_subset_Icc le_rfl (min_le_left _ _)))
      (fun x hx ↦ (hwin x (Ioo_subset_Icc_self hx) (hdint x hx)).trans (by norm_num))
  rcases le_or_gt t' m with hle | hgt
  · exact (h1 t' ⟨ht'.1, hle⟩).trans hB
  · have hmeq : m = T'.manStart (k + 1) := by grind
    have hms_lt : T'.manStart (k + 1) < ts := by rw [← hmeq]; exact lt_of_lt_of_le hgt ht'.2
    have h2 := chain_drive_classfacts_aux_closure (deriv T'.ψ) (T'.manStart (k + 1)) ts 0.1 hms_lt
      (hcont.mono (Icc_subset_Icc ht0D.le le_rfl)) hman t' ⟨by rw [← hmeq]; exact hgt.le, ht'.2⟩
    exact h2.trans hB

end Tower
end BoussinesqBlowup
