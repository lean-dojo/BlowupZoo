/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.MemberRuns
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan

public import BoussinesqBlowup.Original.StageStep.NextStage.Bootstrap
import CAS.CEGA
public import BoussinesqBlowup.Original.Evolution.MemberRuns.HistoryFields

/-!
# Uniqueness of stage runs and the event count

Two partial runs with the same hump length, both with their records and not landed, agree up to the
earlier of their ends (`stageRun_unique`). Agreeing runs share their manoeuvre start, tilts, slow
clock and crossings. An abstract iteration (`stageSystem_extend_aux_iterate`) extends a run step by
step, and its termination uses that the event count of a run is at most `3` and grows at each
switch of the stage law (`stageSystem_extend_aux_evCount_le`,
`stageSystem_extend_aux_evCount_step`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Under the stage hypotheses every built layer satisfies the explicit frequency conditions. -/
theorem stageSystem_local_aux_thr {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) :
    ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N := by
  intro m hm hmk
  have hβ : 0 < (T.P m).β := (T.P m).β_pos
  have hC : 0 ≤ Cg (T.P m).β := by
    have h1 := hD.cg (T.P m).β hβ (T.P m).β_le
    have h2 : 0 ≤ 8 / (T.P m).β + 4 := by positivity
    linarith
  have hN : NStar (T.P m).β ≤ (T.P m).N := by
    have := hD.thr m hm hmk
    have hm0 : m ≠ 0 := by omega
    simpa [TowerData.N, hm0] using this
  exact (nstar_spec (thr4Of Pr Cg Kexp) Cg (T.P m).β (T.P m).N hβ hC ((hD.ndom _ hβ).trans hN)).2

/-- Two descriptions of the crossing of the same run agree on its time and slope. -/
theorem stageRun_unique_aux_slope {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (t₁ : ℝ)
    (hϖ : 0 < T'.varpiS k) (C : ℝ → ℝ) (sv' σv' sv : ℝ) (hpos' : 0 < sv')
    (hlt' : ∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1)
    (heq' : overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1)
    (hslope' : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv' (Iic sv') sv')
    (hC : ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t')
    (hX : Evolution.Tower.Crossed T' k sv) (hle : T'.ofSlow k sv ≤ t₁) :
    sv' = sv ∧ Evolution.Tower.CrossSlope T' k sv σv' := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow k) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hCC : ∀ s, 0 ≤ s → s ≤ sv → C s = T'.childC k (T'.ofSlow k s) := fun s hs hsv ↦ by
    have := hC _ ⟨hof0 s hs, (hofmono hsv).trans hle⟩; rwa [hofs] at this
  have hsv : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have := hX.2.1 sv' ⟨hpos'.le, h⟩
      rw [← hCC sv' hpos'.le h.le, heq'] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := hlt' sv ⟨hX.1.le, h⟩
      rw [hCC sv hX.1.le le_rfl, hX.2.2] at this
      exact absurd this (lt_irrefl _)
  subst hsv
  refine ⟨rfl, ?_⟩
  have hzero : ∀ (ψ₀ C₀ s : ℝ), s ≤ 0 → overTilt ψ₀ (flatControl s) C₀ = 0 := by
    intro ψ₀ C₀ s hs
    have : flatStep s = 0 := by
      unfold flatStep
      rw [max_eq_right hs, min_eq_left zero_le_one, intervalIntegral.integral_same, zero_div]
    unfold overTilt flatControl
    rw [this, mul_zero, Real.tan_zero, mul_zero, zero_div]
  have hagree : ∀ s ∈ Iic sv',
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) =
      overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) := by grind
  exact hslope'.congr (fun s hs ↦ hagree s hs) (hagree sv' self_mem_Iic)

/-- Two partial runs with the same hump length, both with their records and not landed, agree up to
the earlier of their ends. -/
theorem stageRun_unique {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T T₁ T₂ : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (c : ControlMember flatScheme) (t₁ t₂ : ℝ) (h₁ : IsPartialRun T T₁ k c βnext t₁)
    (hB₁ : T₁.BaseOK)
    (hc₁ : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T₁ k s)
    (h₂ : IsPartialRun T T₂ k c βnext t₂) (hB₂ : T₂.BaseOK)
    (hc₂ : ∀ s ∈ Icc (T.t k) t₂, StageRecords Cg Cε T T₂ k s)
    (hnl₁ : Evolution.Tower.NotLandedBefore T₁ k c t₁)
    (hnl₂ : Evolution.Tower.NotLandedBefore T₂ k c t₂) :
    RunsAgreeUpTo T₁ T₂ k (min t₁ t₂) := by
  have hk := hD.hk
  have hSR : T.StateRed k := hD.state.1
  have hκ := hD.kpos
  have hJ : ∀ i, i ≤ k → SiteJetBounds T (T.epsJ Cε) i (T.t k) := fun i hi ↦
    hD.jetsPrefix i hi (T.t k)
      ⟨hSR.t_mono.monotoneOn (show i ∈ {i | i ≤ k} from Set.mem_ofPred.2 hi) (show k ∈
        {i | i ≤ k} from Set.mem_ofPred.2 le_rfl) hi, le_rfl⟩
  have htk₁ : T.t k ≤ t₁ := h₁.2.2.2.1
  have htk₂ : T.t k ≤ t₂ := h₂.2.2.2.1
  have htm₁ : T.t k < T₁.manStart (k + 1) := h₁.2.2.2.2.1
  obtain ⟨ΓOf, hU, hA, hBf⟩ := stepFacts_suppliers Cg Cε T k hk βnext c.D c.D c.lo hSR
    (stageSystem_local_aux_thr NStar Cg Cε Nrow Kexp T k βnext hD)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (ΓOf 0).r := ⟨_, rfl⟩
  set Te : ℝ := max t₁ t₂ + r
  have hr : (ΓOf Te).r = r := by rw [hrdef]; exact (hU.1 _ 0).1
  set Γ : Evolution.Tower.StepConsts k := ΓOf Te
  have hΓ₁ : Evolution.Tower.StepFacts T T₁ k βnext c t₁ Γ := by
    rcases eq_or_lt_of_le htk₁ with h | h
    · have hAf := (one_le_aflat_child_tk (Cg := Cg) (Cε := Cε) hk hD.state hD.abs10 hJ h₁.1).2
      have h0 := hBf hD.state hD.self hD.base c T₁ Te le_rfl le_rfl (h ▸ h₁) hB₁ hAf
        (by rw [hr, h]; linarith [le_max_left t₁ t₂])
      rw [h] at h0; exact h0
    · have hwf := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T₁ t₁ h₁ t₁ ⟨h, le_rfl⟩
        (fun u hu ↦ (hc₁ u hu).2.2.1)
      exact hA c T₁ t₁ Te le_rfl le_rfl h h₁ hB₁ hwf.1 hwf.2 hc₁ hnl₁
          (by rw [hr]; linarith [le_max_left t₁ t₂])
  have hΓ₂ : Evolution.Tower.StepFacts T T₂ k βnext c t₂ Γ := by
    rcases eq_or_lt_of_le htk₂ with h | h
    · have hAf := (one_le_aflat_child_tk (Cg := Cg) (Cε := Cε) hk hD.state hD.abs10 hJ h₂.1).2
      have h0 := hBf hD.state hD.self hD.base c T₂ Te le_rfl le_rfl (h ▸ h₂) hB₂ hAf
        (by rw [hr, h]; linarith [le_max_right t₁ t₂])
      rw [h] at h0; exact h0
    · have hwf := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T₂ t₂ h₂ t₂ ⟨h, le_rfl⟩
        (fun u hu ↦ (hc₂ u hu).2.2.1)
      exact hA c T₂ t₂ Te le_rfl le_rfl h h₂ hB₂ hwf.1 hwf.2 hc₂ hnl₂
          (by rw [hr]; linarith [le_max_right t₁ t₂])
  obtain ⟨XMU1, XMU2⟩ := Evolution.Tower.members_agree_preCrossing T T₁ T₂ k βnext c c t₁ t₂ Γ h₁
      hB₁ hΓ₁ h₂ hB₂ hΓ₂
  by_cases hcase : ∀ sv : ℝ, Evolution.Tower.Crossed T₁ k sv → min t₁ t₂ ≤ T₁.ofSlow k sv
  · exact XMU1 (min t₁ t₂) le_rfl hcase
  push Not at hcase
  obtain ⟨sv, hX, hsvτ⟩ := hcase
  have hfr : 0 < T.frakA k := by unfold TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hρ : 0 < T.rho k := by
    unfold TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl) (hSR.Aflat_pos (k - 1) (by omega))
  have hψ₁ : 0 < T₁.psi0 (k + 1) := (steerSched_pos T k hfr hρ (T₁.P (k + 1)) h₁.2.2.1).2
  have hϖ₁0 : 0 ≤ T₁.varpiS k := by
    unfold TowerData.varpiS; exact mul_nonneg hψ₁.le (Real.sqrt_nonneg _)
  have hm₁ : T₁.manStart (k + 1) ≤ T₁.ofSlow k sv := by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hX.1.le hϖ₁0)
  have hms₁ : T₁.manStart (k + 1) ≤ min t₁ t₂ := hm₁.trans hsvτ.le
  have hm₁t₁ : T₁.manStart (k + 1) ≤ t₁ := hms₁.trans (min_le_left _ _)
  have hϖ₁ : 0 < T₁.varpiS k := hΓ₁.boxOK.varpi.trans_le (hΓ₁.varpi hm₁t₁).1
  have hsvle₁ : T₁.ofSlow k sv ≤ t₁ := hsvτ.le.trans (min_le_left _ _)
  obtain ⟨-, ψr, pe, C₁, SD, -, -, hexc, hCψ⟩ := stepFacts_suppliers_aux_pr_man h₁ hm₁t₁
  obtain ⟨sv', σv, hpos', hlt', heq', hslope', -, -⟩ := hexc
  obtain ⟨rfl, hS⟩ := stageRun_unique_aux_slope T₁ k t₁ hϖ₁ C₁ sv' σv sv hpos' hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hsvle₁
  obtain ⟨hX₂, hS₂, hofsv, hϖeq, hψeq, hmseq⟩ := XMU2 sv' σv hms₁ hX hS hsvτ.le
  have hm₂t₂ : T₂.manStart (k + 1) ≤ t₂ := by rw [hmseq]; exact hms₁.trans (min_le_right _ _)
  have hofs : ∀ s, T₂.ofSlow k s = T₁.ofSlow k s := fun s ↦ by
    unfold TowerData.ofSlow; rw [hmseq, hϖeq]
  have hofmono : Monotone (T₁.ofSlow k) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ₁.le]
  have hagA : RunsAgreeUpTo T₁ T₂ k (T₁.ofSlow k sv') :=
    XMU1 _ hsvτ.le (fun sv'' h'' ↦ by rw [Evolution.Tower.crossed_unique T₁ k hX h''])
  have hbase : T₁.base = T₂.base := by rw [h₁.1.base, h₂.1.base]
  have hmono : ∀ m, 1 ≤ m → m ≤ k + 1 → T.tIn m ≤ T.t k := fun m _ hm' ↦ by
    have := hΓ₁.frameOK.tIn_mono m (k + 1) hm'
    have e1 : (Evolution.Tower.frameOf T k βnext Γ.box.Tera).tIn m = T.tIn m := by
      change T.tIn (min m (k + 1)) = _; rw [min_eq_left hm']
    have e2 : (Evolution.Tower.frameOf T k βnext Γ.box.Tera).tIn (k + 1) = T.t k := by
      change T.tIn (min (k + 1) (k + 1)) = _; rw [min_self]; change T.t (k + 1 - 1) =
          _; rw [Nat.add_sub_cancel]
    rw [e1, e2] at this; exact this
  have htin : ∀ τ', T.t k ≤ τ' → ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.tIn m = T.tIn m ∧ T.tIn m ≤ τ' :=
    fun τ' hτ' m hm hm' ↦
    ⟨by change T₁.t (m - 1) = T.t (m - 1); exact (h₁.1.times (m - 1) (by omega)).1,
      (hmono m hm hm').trans hτ'⟩
  have hka : T.t k ≤ T₁.ofSlow k sv' := htm₁.le.trans hm₁
  have hZa : ∀ s ∈ Icc 0 (T₁.ofSlow k sv'), (Evolution.Tower.historyOf T T₁ k βnext Γ.box.Tera) s =
      (Evolution.Tower.historyOf T T₂ k βnext Γ.box.Tera) s :=
    Evolution.Tower.historyOf_congr_of_agree T T₁ T₂ k βnext Γ.box.Tera _ hagA hbase (htin _ hka)
  set pd : Evolution.Tower.PhaseData :=
    Evolution.Tower.phaseDataOf T₁ k sv' σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor with hpd
  have hpd₂ : Evolution.Tower.phaseDataOf T₂ k sv' σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor =
      pd := by
    rw [hpd]; unfold Evolution.Tower.phaseDataOf; rw [hψeq, hϖeq, hmseq, hofsv]
  have hT₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have hIn : pd.InBox Γ.box :=
    ⟨hΓ₁.psi0 hm₁t₁, hΓ₁.varpi hm₁t₁, ⟨hΓ₁.manStart hm₁t₁, hm₁t₁.trans hT₁⟩,
      ⟨(hΓ₁.manStart hm₁t₁).trans hm₁, (hsvle₁.trans hT₁).trans
        ((le_add_of_nonneg_right (div_nonneg zero_le_one hΓ₁.boxOK.varpi.le)).trans hΓ₁.boxOK.Tx)⟩,
      hΓ₁.slope sv' σv hX hsvle₁ hS, hΓ₁.D, rfl, rfl, rfl⟩
  have hFOK := hΓ₁.frameOK
  obtain ⟨RJ, hRJ0, -, hfield⟩ :=
    Evolution.Tower.tower_field (Evolution.Tower.frameOf T k βnext Γ.box.Tera) κ Pr
      Γ.box.Tera Γ.R
        Γ.γ Γ.c Γ.r₀ hFOK
  have hwfc₁ : ∀ s ∈ Ioo (T.t k) t₁, (T₁.bg (k + 1) s).WellFormed := fun s hs ↦
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T₁ t₁ h₁ s ⟨hs.1, hs.2.le⟩
      (fun u hu ↦ (hc₁ u ⟨hu.1, hu.2.trans hs.2.le⟩).2.2.1)).1
  have hwfc₂ : ∀ s ∈ Ioo (T.t k) t₂, (T₂.bg (k + 1) s).WellFormed := fun s hs ↦
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T₂ t₂ h₂ s ⟨hs.1, hs.2.le⟩
      (fun u hu ↦ (hc₂ u ⟨hu.1, hu.2.trans hs.2.le⟩).2.2.1)).1
  have post₁ := Evolution.Tower.run_solvesStagePost Cg Cε T T₁ k βnext c t₁ Γ h₁ hB₁ hΓ₁
    (fun _ s hs ↦ hc₁ s ⟨hs.1, hs.2.le⟩) hwfc₁
  have post₂ := Evolution.Tower.run_solvesStagePost Cg Cε T T₂ k βnext c t₂ Γ h₂ hB₂ hΓ₂
    (fun _ s hs ↦ hc₂ s ⟨hs.1, hs.2.le⟩) hwfc₂
  obtain ⟨Lv, Mv, -, -, hregV⟩ :=
    Evolution.Tower.lawV_reg (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.box hΓ₁.boxOK
      Γ.R Γ.γ Γ.c Γ.r₀
        hFOK.R_nonneg hFOK.c_pos hRJ0
  obtain ⟨LV, MV, -, -, hVFV⟩ := hfield Lv Mv
  set b : ℝ := min (min t₁ t₂) (T₁.ofSlow k (sv' + c.D))
  have hab : T₁.ofSlow k sv' ≤ b := le_min hsvτ.le (hofmono (by linarith [c.lo, flatScheme.u0_eq]))
  have hb₁ : b ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hb₂ : b ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hZb : ∀ s ∈ Icc 0 b, (Evolution.Tower.historyOf T T₁ k βnext Γ.box.Tera) s =
      (Evolution.Tower.historyOf T T₂ k βnext Γ.box.Tera) s :=
    Evolution.Tower.members_agree_aux_phase T T₁ T₂ k βnext c c t₁ t₂ Γ hΓ₁ hΓ₂
      (Evolution.Tower.lawV (Evolution.Tower.frameOf T k βnext Γ.box.Tera) pd)
        (hVFV _ (hregV pd hIn))
      _ b hka hab hb₁ hb₂ hZa
      (fun t ht ↦ post₁.overTilt sv' σv hm₁t₁ hX hS t
        ⟨ht.1, lt_min (ht.2.trans_le hb₁) (ht.2.trans_le (min_le_right _ _))⟩)
      (fun t ht ↦ by
        have := post₂.overTilt sv' σv hm₂t₂ hX₂ hS₂ t
          ⟨by rw [hofs]; exact ht.1,
            lt_min (ht.2.trans_le hb₂) (by rw [hofs]; exact ht.2.trans_le (min_le_right _ _))⟩
        rwa [hpd₂] at this)
  have hZτ : ∀ s ∈ Icc 0 (min t₁ t₂), (Evolution.Tower.historyOf T T₁ k βnext Γ.box.Tera) s =
      (Evolution.Tower.historyOf T T₂ k βnext Γ.box.Tera) s := by
    rcases le_or_gt (min t₁ t₂) (T₁.ofSlow k (sv' + c.D)) with hτl | hτl
    · rw [show b = min t₁ t₂ from min_eq_left hτl] at hZb; exact hZb
    · have hbeq : b = T₁.ofSlow k (sv' + c.D) := min_eq_right hτl.le
      obtain ⟨Lh, Mh, -, -, hregH⟩ :=
        Evolution.Tower.lawH_reg (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.box
          hΓ₁.boxOK Γ.R Γ.γ Γ.c
            Γ.r₀ hFOK.R_nonneg
        hFOK.c_pos hRJ0
      obtain ⟨LH, MH, -, -, hVFH⟩ := hfield Lh Mh
      exact Evolution.Tower.members_agree_aux_phase T T₁ T₂ k βnext c c t₁ t₂ Γ hΓ₁ hΓ₂
          (Evolution.Tower.lawH (Evolution.Tower.frameOf T k βnext Γ.box.Tera) pd)
        (hVFH _ (hregH pd hIn)) b (min t₁ t₂) (hka.trans hab) (min_le_left _ _)
          (min_le_left _ _) (min_le_right _ _) hZb
        (fun t ht ↦ post₁.hold sv' σv hm₁t₁ hX hS t ⟨hbeq ▸ ht.1, ht.2.trans_le (min_le_left _ _)⟩)
        (fun t ht ↦ by
          have := post₂.hold sv' σv hm₂t₂ hX₂ hS₂ t ⟨by rw [hofs, ← hbeq]; exact ht.1,
              ht.2.trans_le (min_le_right _ _)⟩
          rwa [hpd₂] at this)
  exact Evolution.Tower.members_agree_aux_agree T T₁ T₂ k βnext c c t₁ t₂ Γ h₁ hB₁ hΓ₁ h₂ hB₂
      hΓ₂ (min t₁ t₂)
    (min_le_left _ _) (min_le_right _ _) (le_min htk₁ htk₂) hZτ (fun _ ↦ hmseq.symm)

/-- An abstract iteration: if every good non-landed state either extends by `δ` or passes one of at
most three events, and the time of non-landed states is bounded, some good state has landed. -/
theorem stageSystem_extend_aux_iterate {σ : Type*} (good landed : σ → Prop)
    (time : σ → ℝ) (cnt : σ → ℕ)
    (δ H t0 : ℝ) (hδ : 0 < δ) (hcnt : ∀ s, good s → cnt s ≤ 3)
    (hapr : ∀ s, good s → ¬ landed s → time s ≤ t0 + H)
    (hstep : ∀ s, good s → ¬ landed s → ∃ s', good s' ∧ cnt s ≤ cnt s' ∧
      (time s' = time s + δ ∨ (time s < time s' ∧ cnt s < cnt s')))
    (s₀ : σ) (h₀ : good s₀) (ht₀ : t0 ≤ time s₀) :
    ∃ s, good s ∧ landed s := by
  have key : ∀ n : ℕ, ∃ s, good s ∧ (landed s ∨ t0 + n * δ ≤ time s + δ * cnt s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨s₀, h₀, Or.inr ?_⟩
      have : (0 : ℝ) ≤ δ * cnt s₀ := by positivity
      push_cast; linarith
    | succ n ih =>
      obtain ⟨s, hs, hl | hV⟩ := ih
      · exact ⟨s, hs, Or.inl hl⟩
      · by_cases hl : landed s
        · exact ⟨s, hs, Or.inl hl⟩
        obtain ⟨s', hs', hc, hadv⟩ := hstep s hs hl
        refine ⟨s', hs', Or.inr ?_⟩
        have hc' : (cnt s : ℝ) ≤ cnt s' := by exact_mod_cast hc
        rcases hadv with h1 | ⟨h2, h3⟩
        · push_cast at hV ⊢
          nlinarith
        · have h3' : (cnt s : ℝ) + 1 ≤ cnt s' := by exact_mod_cast h3
          push_cast at hV ⊢
          nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((H + 3 * δ) / δ)
  obtain ⟨s, hs, hl | hV⟩ := key n
  · exact ⟨s, hs, hl⟩
  · by_contra hcon
    have hnl : ¬ landed s := fun h ↦ hcon ⟨s, hs, h⟩
    have h1 := hapr s hs hnl
    have h2 : (cnt s : ℝ) ≤ 3 := by exact_mod_cast hcnt s hs
    have h3 : H + 3 * δ < n * δ := by
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    nlinarith

/-- Two agreeing partial runs have the same manoeuvre start, tilt, slow clock and child tilt. -/
theorem stageSystem_extend_aux_persist_clock {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme) (βnext t₁ t₂ τ : ℝ)
    (hmono : T.t (k - 1) ≤ T.t k)
    (h₁ : IsPartialRun T T₁ k c βnext t₁) (h₂ : IsPartialRun T T₂ k c βnext t₂)
    (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂)
    (hag : RunsAgreeUpTo T₂ T₁ k τ) (hms : T₁.manStart (k + 1) ≤ τ ∨ T₂.manStart (k + 1) ≤ τ) :
    T₂.manStart (k + 1) = T₁.manStart (k + 1) ∧ T₂.psi0 (k + 1) = T₁.psi0 (k + 1) ∧
      T₂.varpiS k = T₁.varpiS k ∧ (∀ s, T₂.ofSlow k s = T₁.ofSlow k s) ∧
      ∀ u ∈ Icc (T.t k) τ, T₂.childC k u = T₁.childC k u := by
  obtain ⟨hψ, -, hkin, hman⟩ := hag
  have hms_eq : T₂.manStart (k + 1) = T₁.manStart (k + 1) := hman hms.symm
  have hag₁ := stepFacts_suppliers_aux_pr_agrees h₁
  have hst₁ := stepFacts_suppliers_aux_pr_steer h₁
  have hlt₁ := stepFacts_suppliers_aux_pr_lt h₁
  have hman₁ := stepFacts_suppliers_aux_pr_man h₁
  have hag₂ := stepFacts_suppliers_aux_pr_agrees h₂
  have hst₂ := stepFacts_suppliers_aux_pr_steer h₂
  have hman₂ := stepFacts_suppliers_aux_pr_man h₂
  have hms₁ : T₁.manStart (k + 1) ≤ t₁ := by rcases hms with h | h <;> linarith
  have hms₂ : T₂.manStart (k + 1) ≤ t₂ := by rcases hms with h | h <;> linarith
  have hmsτ : T₁.manStart (k + 1) ≤ τ := by rcases hms with h | h <;> linarith
  have hbase : T₂.base = T₁.base := hag₂.base.trans hag₁.base.symm
  have hP : ∀ m, m ≤ k → T₂.P m = T₁.P m :=
    fun m hm ↦ (hag₂.params m hm).1.trans (hag₁.params m hm).1.symm
  have ht : ∀ m, m ≤ k → T₂.t m = T₁.t m :=
    fun m hm ↦ (hag₂.times m hm).1.trans (hag₁.times m hm).1.symm
  have ht₂ : ∀ m, m ≤ k → T₂.t m = T.t m := fun m hm ↦ (hag₂.times m hm).1
  have hN : ∀ m, m ≤ k → T₂.N m = T₁.N m := by
    intro m hm; unfold TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have htIn : ∀ m, m ≤ k + 1 → T₂.tIn m = T₁.tIn m := fun m hm ↦ ht (m - 1) (by omega)
  have htIn₂ : ∀ m, m ≤ k + 1 → T₂.tIn m = T.t (m - 1) := fun m hm ↦ ht₂ (m - 1) (by omega)
  have hX : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T₂.tIn m) τ, T₂.X m u = T₁.X m u :=
    fun m hm1 hm u hu ↦ funext ((hkin m hm1 hm u hu).1)
  have hRhat : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T₂.tIn m) τ, ∀ s ∈ Icc (T₂.tIn m) τ,
      T₂.Rhat m u s = T₁.Rhat m u s := fun m hm1 hm u hu s hs ↦ ((hkin m hm1 hm u hu).2 s hs).2
  have hk_era : T₂.tIn k ≤ T₂.manStart (k + 1) := by grind
  have hmsI : T₂.manStart (k + 1) ∈ Icc (T₂.tIn k) τ := ⟨hk_era, hms_eq ▸ hmsτ⟩
  have hxiN : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T₂.tIn m) τ, T₂.xiN m u = T₁.xiN m u := by
    intro m hm u hu
    unfold TowerData.xiN
    split_ifs with h0
    · rw [hψ u hu.2]
    · rw [hX m (by omega) hm u hu]
  have hgrowth : 1 ≤ k → ∀ u ∈ Icc (T₂.tIn k) τ, T₂.growth k u = T₁.growth k u := by
    intro hk u hu
    unfold TowerData.growth
    rw [hRhat k hk (by omega) u hu (T₂.tIn k) ⟨le_rfl, hu.1.trans hu.2⟩, htIn k (by omega)]
  have hTheta : ∀ u ∈ Icc (T₂.tIn k) τ, T₂.Theta k u = T₁.Theta k u := by
    intro u hu
    unfold TowerData.Theta
    split_ifs with h0
    · rw [hbase]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      unfold TowerData.ramp
      rw [hgrowth hk u hu, hN (k - 1) (by omega), htIn k (by omega), hP k le_rfl]
  have hAgrad : ∀ u ∈ Icc (T₂.tIn k) τ, T₂.Agrad k u = T₁.Agrad k u := by
    intro u hu
    unfold TowerData.Agrad TowerData.xi
    rw [hTheta u hu, hN k le_rfl, hxiN k (by omega) u hu]
  have haP₁ := (hman₁ hms₁).1
  have haP₂ := (hman₂ hms₂).1
  have hpsi : T₂.psi0 (k + 1) = T₁.psi0 (k + 1) := by
    unfold TowerData.psi0 LayerParams.psi0
    rw [hst₁, hst₂, haP₁, haP₂]
    unfold TowerData.frakAman
    rw [hAgrad _ hmsI, hms_eq]
  have hvarpi : T₂.varpiS k = T₁.varpiS k := by
    unfold TowerData.varpiS
    rw [hpsi, hAgrad _ hmsI, hms_eq]
  have hofSlow : ∀ s, T₂.ofSlow k s = T₁.ofSlow k s := by
    intro s; unfold TowerData.ofSlow; rw [hms_eq, hvarpi]
  refine ⟨hms_eq, hpsi, hvarpi, hofSlow, fun u hu ↦ ?_⟩
  have huk : u ∈ Icc (T₂.tIn k) τ := ⟨by rw [htIn₂ k (by omega)]; exact hmono.trans hu.1, hu.2⟩
  have huk1 : u ∈ Icc (T₂.tIn (k + 1)) τ := ⟨by rw [htIn₂ (k + 1) le_rfl]; exact hu.1, hu.2⟩
  unfold TowerData.childC
  rw [hpsi, hxiN k (by omega) u huk, hxiN (k + 1) le_rfl u huk1]

/-- A crossing of one run before the agreement time is a crossing of the other at the same time. -/
private theorem stageSystem_extend_aux_persist_crossed {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme) (βnext t₁ t₂ τ : ℝ)
    (hmono : T.t (k - 1) ≤ T.t k)
    (h₁ : IsPartialRun T T₁ k c βnext t₁) (h₂ : IsPartialRun T T₂ k c βnext t₂)
    (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂)
    (hag : RunsAgreeUpTo T₂ T₁ k τ) (hpos : 0 ≤ T₁.varpiS k) :
    ∀ sv : ℝ, Evolution.Tower.Crossed T₁ k sv → T₁.ofSlow k sv ≤ τ →
    Evolution.Tower.Crossed T₂ k sv ∧
    T₂.ofSlow k sv = T₁.ofSlow k sv ∧
      ∀ s, T₂.ofSlow k s = T₁.ofSlow k s := by
  intro sv hcr hle
  obtain ⟨hsv, hbefore, hat⟩ := hcr
  have hlt₁ : T.t k < T₁.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt h₁
  have hmon : ∀ s s', s ≤ s' → T₁.ofSlow k s ≤ T₁.ofSlow k s' := by
    intro s s' hss'
    unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hpos
    linarith
  have hms : T₁.manStart (k + 1) ≤ τ := by
    have h0 : T₁.ofSlow k 0 = T₁.manStart (k + 1) := by unfold TowerData.ofSlow; simp
    have := hmon 0 sv hsv.le
    linarith
  obtain ⟨_, hpsi, _, hofSlow, hC⟩ :=
    stageSystem_extend_aux_persist_clock T T₁ T₂ k c βnext t₁ t₂ τ hmono h₁ h₂ hτ₁ hτ₂
      hag (Or.inl hms)
  have hrange : ∀ s ∈ Icc 0 sv, T₁.ofSlow k s ∈ Icc (T.t k) τ := by
    intro s hs
    refine ⟨?_, (hmon s sv hs.2).trans hle⟩
    have h0 : T₁.ofSlow k 0 = T₁.manStart (k + 1) := by unfold TowerData.ofSlow; simp
    have := hmon 0 s hs.1
    linarith
  refine ⟨⟨hsv, fun s hs ↦ ?_, ?_⟩, hofSlow sv, hofSlow⟩
  · rw [hpsi, hofSlow, hC _ (hrange s ⟨hs.1, hs.2.le⟩)]
    exact hbefore s hs
  · rw [hpsi, hofSlow, hC _ (hrange sv ⟨hsv.le, le_rfl⟩)]
    exact hat

/-- Agreement of two partial runs up to `τ` is symmetric. -/
private theorem stageSystem_extend_aux_agree_symm {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ t₂ τ : ℝ)
    (h₁ : IsPartialRun T T₁ k c βnext t₁) (h₂ : IsPartialRun T T₂ k c βnext t₂)
    (hag : RunsAgreeUpTo T₂ T₁ k τ) :
    RunsAgreeUpTo T₁ T₂ k τ :=
  RunsAgreeUpTo.symm_of_tIn (fun m hm ↦ by
    unfold TowerData.tIn
    rw [((stepFacts_suppliers_aux_pr_agrees h₁).times (m - 1) (by omega)).1,
      ((stepFacts_suppliers_aux_pr_agrees h₂).times (m - 1) (by omega)).1]) hag

/-- Not having landed passes from one run to an agreeing one. -/
theorem stageSystem_extend_aux_nl_transfer {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme) (βnext t₁ t₂ τ : ℝ)
    (hmono : T.t (k - 1) ≤ T.t k)
    (h₁ : IsPartialRun T T₁ k c βnext t₁) (h₂ : IsPartialRun T T₂ k c βnext t₂)
    (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂)
    (hag : RunsAgreeUpTo T₂ T₁ k τ) (hpos₂ : 0 ≤ T₂.varpiS k)
    (hnl : Evolution.Tower.NotLandedBefore T₁ k c τ) : ∀ sv, Evolution.Tower.Crossed T₂ k sv →
    T₂.slow k τ ≤ sv + c.D := by
  intro sv hcr
  have hsv : 0 < sv := hcr.1
  have hD : 0 < c.D := c.pos
  have hslow : ∀ u, T₂.slow k u = T₂.varpiS k * (u - T₂.manStart (k + 1)) := by
    intro u; unfold TowerData.slow TowerData.varpiS; ring
  rcases hpos₂.eq_or_lt with hz | hpos
  · rw [hslow, ← hz, zero_mul]; linarith
  have hso : ∀ s, T₂.slow k (T₂.ofSlow k s) = s := by
    intro s; rw [hslow]; unfold TowerData.ofSlow; field_simp; ring
  have hmon : ∀ a b', a ≤ b' → T₂.slow k a ≤ T₂.slow k b' := by
    intro a b' h; rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  by_cases hle : T₂.ofSlow k sv ≤ τ
  · obtain ⟨hcr₁, _, hofall⟩ := stageSystem_extend_aux_persist_crossed T T₂ T₁ k c βnext t₂ t₁ τ
        hmono h₂ h₁ hτ₂ hτ₁
      (stageSystem_extend_aux_agree_symm T T₁ T₂ k c βnext t₁ t₂ τ h₁ h₂ hag) hpos.le sv hcr hle
    have h := hnl sv hcr₁
    rw [hofall] at h
    have := hmon _ _ h
    rwa [hso] at this
  · push Not at hle
    have := hmon _ _ hle.le
    rw [hso] at this; linarith

/-- A partial run has a nonnegative slow rate. -/
theorem stageSystem_extend_aux_varpiS_nonneg {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t : ℝ)
    (h : IsPartialRun T T' k c βnext t) (hsteer : 0 < T.steerSched (k + 1)) : 0 ≤ T'.varpiS k := by
  unfold TowerData.varpiS TowerData.psi0 LayerParams.psi0
  rw [stepFacts_suppliers_aux_pr_steer h]
  exact mul_nonneg (mul_nonneg hsteer.le (Real.rpow_nonneg (T'.P (k + 1)).aPrev_pos.le _))
      (Real.sqrt_nonneg _)

/-- An indicator is monotone in its proposition. -/
theorem stageSystem_extend_aux_ind_mono {p q : Prop} {dp : Decidable p}
    {dq : Decidable q} (h : p → q) :
    @ite ℕ p dp 1 0 ≤ @ite ℕ q dq 1 0 := by grind

/-- An indicator increases strictly from a false to a true proposition. -/
theorem stageSystem_extend_aux_ind_lt {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    (hp : ¬ p) (hq : q) :
    @ite ℕ p dp 1 0 < @ite ℕ q dq 1 0 := by simp [hp, hq]

/-- An indicator is at most `1`. -/
theorem stageSystem_extend_aux_ind_le_one {p : Prop} {dp : Decidable p} : @ite ℕ p dp 1 0 ≤ 1 := by
  split_ifs <;> simp

/-- The event count of a run (manoeuvre started, crossed, hump ended) is at most `3`. -/
theorem stageSystem_extend_aux_evCount_le {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (t : ℝ) :
    ((@ite ℕ (T'.manStart (k + 1) ≤ t) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k (sv + c.D) ≤ t)
        (Classical.dec _) 1 0)) ≤
      3 := by
  have a := @stageSystem_extend_aux_ind_le_one (T'.manStart (k + 1) ≤ t) (Classical.dec _)
  have b := @stageSystem_extend_aux_ind_le_one (∃ sv,
      Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t)
      (Classical.dec _)
  have c' := @stageSystem_extend_aux_ind_le_one (∃ sv, Evolution.Tower.Crossed T' k sv ∧
      T'.ofSlow k (sv + c.D) ≤ t) (Classical.dec _)
  omega

/-- A step that stops at a switch of the stage law increases the event count. -/
theorem stageSystem_extend_aux_evCount_step {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme) (βnext t₁ t₂ τ u : ℝ)
    (hmono : T.t (k - 1) ≤ T.t k)
    (h₁ : IsPartialRun T T₁ k c βnext t₁) (h₂ : IsPartialRun T T₂ k c βnext t₂)
    (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂)
    (hag : RunsAgreeUpTo T₂ T₁ k τ) (hpos : 0 ≤ T₁.varpiS k) (hτu : τ ≤ u) :
    ((@ite ℕ (T₁.manStart (k + 1) ≤ τ) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k sv ≤ τ) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k (sv + c.D) ≤ τ)
        (Classical.dec _) 1 0)) ≤
      ((@ite ℕ (T₂.manStart (k + 1) ≤ u) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k sv ≤ u)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k (sv + c.D) ≤ u)
          (Classical.dec _) 1 0)) ∧
    (τ < u → Evolution.Tower.SwitchAt T₂ k c u →
      ((@ite ℕ (T₁.manStart (k + 1) ≤ τ) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k sv ≤ τ)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k (sv + c.D) ≤ τ)
          (Classical.dec _) 1 0)) <
        ((@ite ℕ (T₂.manStart (k + 1) ≤ u) (Classical.dec _) 1 0) +
          (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k sv ≤ u)
            (Classical.dec _) 1 0) +
          (@ite ℕ (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k (sv + c.D) ≤ u)
            (Classical.dec _) 1 0))) := by
  have hD : 0 < c.D := c.pos
  have hmon₁ : ∀ s s', s ≤ s' → T₁.ofSlow k s ≤ T₁.ofSlow k s' := by
    intro s s' hss'
    unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hpos
    linarith
  have P := stageSystem_extend_aux_persist_crossed T T₁ T₂ k c βnext t₁ t₂ τ hmono h₁ h₂
      hτ₁ hτ₂ hag hpos
  have i1 : T₁.manStart (k + 1) ≤ τ → T₂.manStart (k + 1) ≤ u := fun h ↦ by
    have := hag.2.2.2 (Or.inr h); linarith
  have i2 : (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k sv ≤ τ) →
      ∃ sv, Evolution.Tower.Crossed T₂ k sv ∧
      T₂.ofSlow k sv ≤ u :=
    fun ⟨sv, hc, hle⟩ ↦ ⟨sv, (P sv hc hle).1, by rw [(P sv hc hle).2.1]; linarith⟩
  have i3 : (∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k (sv + c.D) ≤ τ) →
      ∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k (sv + c.D) ≤ u := fun ⟨sv, hc, hle⟩ ↦ by
    have hle' : T₁.ofSlow k sv ≤ τ := (hmon₁ sv (sv + c.D) (by linarith)).trans hle
    exact ⟨sv, (P sv hc hle').1, by rw [(P sv hc hle').2.2]; linarith⟩
  constructor
  · exact Nat.add_le_add (Nat.add_le_add (stageSystem_extend_aux_ind_mono i1)
        (stageSystem_extend_aux_ind_mono i2)) (stageSystem_extend_aux_ind_mono i3)
  · intro hlt hsw
    have n1 : u = T₂.manStart (k + 1) → ¬ T₁.manStart (k + 1) ≤ τ := fun hu h ↦ by
      have := hag.2.2.2 (Or.inr h); linarith
    have n2 : (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ u = T₂.ofSlow k sv) →
        ¬ ∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k sv ≤ τ :=
      fun ⟨sv, hc, hu⟩ ⟨sv', hc', hle'⟩ ↦ by
        have hc'' := (P sv' hc' hle').1
        have := Evolution.Tower.crossed_unique T₂ k hc hc''
        subst this
        rw [(P sv hc' hle').2.1] at hu; linarith
    have n3 : (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ u = T₂.ofSlow k (sv + c.D)) →
        ¬ ∃ sv, Evolution.Tower.Crossed T₁ k sv ∧ T₁.ofSlow k (sv + c.D) ≤ τ :=
          fun ⟨sv, hc, hu⟩ ⟨sv', hc', hle'⟩ ↦ by
      have hle'' : T₁.ofSlow k sv' ≤ τ := (hmon₁ sv' (sv' + c.D) (by linarith)).trans hle'
      have hc'' := (P sv' hc' hle'').1
      have := Evolution.Tower.crossed_unique T₂ k hc hc''
      subst this
      rw [(P sv hc' hle'').2.2] at hu; linarith
    have y1 : u = T₂.manStart (k + 1) → T₂.manStart (k + 1) ≤ u := fun h ↦ h ▸ le_rfl
    have y2 : (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ u = T₂.ofSlow k sv) →
        ∃ sv, Evolution.Tower.Crossed T₂ k sv ∧
        T₂.ofSlow k sv ≤ u :=
      fun ⟨sv, hc, hu⟩ ↦ ⟨sv, hc, hu ▸ le_rfl⟩
    have y3 : (∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ u = T₂.ofSlow k (sv + c.D)) →
        ∃ sv, Evolution.Tower.Crossed T₂ k sv ∧ T₂.ofSlow k (sv + c.D) ≤ u :=
          fun ⟨sv, hc, hu⟩ ↦ ⟨sv, hc, hu ▸ le_rfl⟩
    have m1 := @stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i1
    have m2 := @stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i2
    have m3 := @stageSystem_extend_aux_ind_mono _ _ (Classical.dec _) (Classical.dec _) i3
    rcases hsw with h | h | h
    · have s := @stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n1 h) (y1 h); omega
    · have s := @stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n2 h) (y2 h); omega
    · have s := @stageSystem_extend_aux_ind_lt _ _ (Classical.dec _) (Classical.dec _)
          (n3 h) (y3 h); omega

/-- `e^(5e-7) · 3.75 ≤ 3.8`. -/
theorem stageSystem_extend_aux_exp_small : Real.exp (5e-7) * 3.75 ≤ 3.8 := by cega

end Tower
end BoussinesqBlowup
