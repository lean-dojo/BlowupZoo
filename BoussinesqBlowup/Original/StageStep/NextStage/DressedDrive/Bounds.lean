/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.StageStep.Landing.PreCrossing
import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.History
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.DriveWindow
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget
import CAS.CEGA
public import BoussinesqBlowup.Original.Evolution.StageLaws.Laws.Regularity
public import BoussinesqBlowup.Original.StageStep.Landing.PreCrossing.DressedPrefix

/-!
# Bounds along the dressed manoeuvre

During the manoeuvre the stage follows the dressed reduced equation with its dressing in the box
(`chain_drive_man_dressed`). Along the way a dressed run keeps its prefix envelope before the
crossing (`DressedRun.prefixEnv`), the coast bound `C ≤ 3/5` up to slow time `1`
(`DressedRun.coast`), the crossing by slow time `2.1` (`DressedRun.cross21`) and the floor and cap
of the child tilt (`DressedRun.childC_floor_abs_le`), and the parent's gradient size and the cross
level `khat` stay near their values at the start.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- A dressing in the realised Big box at `k = 1` or Small box for `k ≥ 2` has `|ε_i| ≤ 0.0015`,
`|Λ| ≤ 0.00032` and `|η_add| ≤ 0.002`. -/
theorem chain_drive_man_dressed_aux_boxNum (k : ℕ) (hk : 1 ≤ k) (d : ReducedSystem.Dressing)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox) :
    (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧ (∀ s, |d.Λ s| ≤ 0.00032) ∧
    (∀ s, |d.ηadd s| ≤ 0.002) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have h1 : k = 1 := by omega
    have hb := hbig h1
    refine ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, fun s ↦ hb.lam s, fun s ↦
        (hb.eta s).trans (by norm_num)⟩
  · have hb := hsmall h
    refine ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
        (hb.eps3 s).trans (by norm_num)⟩,
      fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩

/-- Before the crossing a dressed run has `0 ≤ Φ ≤ 1.0015 s` and `C` within `0.01 s` of
`psi0 entryX + [0, 1.0015 s^2 / 2]`. -/
theorem DressedRun.prefixEnv {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU0 : 0 < T'.slow k U) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∃ sv : ℝ, 0 < sv ∧
      (sv ≤ T'.slow k U → 1 ≤ sv ∧
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
          (T'.childC k (T'.ofSlow k s)) < 1) ∧
        overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1) ∧
      (∀ s ∈ Ico 0 (min (T'.slow k U) sv),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1) ∧
      MonotoneOn (fun s ↦ (T'.zOf k s).Φ) (Icc 0 (min (T'.slow k U) sv)) ∧
      ∀ s ∈ Icc 0 (min (T'.slow k U) sv), 0 ≤ (T'.zOf k s).Φ ∧ (T'.zOf k s).Φ ≤ 1.0015 * s ∧
        T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.zOf k s).C ∧
        (T'.zOf k s).C ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) +
          1.0015 * s ^ 2 / 2 + 0.01 * s := by
  obtain ⟨sv, σv, hpos, -, hinit, -, hsolF, hbef, hX, -⟩ := hR.preCrossing
    hϖ hψ₀ hΘ₀ hsvc (by linarith) U hU d hd1 hsol
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hT0 : 0 < min (T'.slow k U) sv := lt_min hU0 hpos
  have hT4 : min (T'.slow k U) sv ≤ 4 := (min_le_left _ _).trans hU4
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  obtain ⟨hmono, -, -, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ hη hT0 hT4 hinit'
    hsolF.1 hsolF.2
  refine ⟨sv, hpos, fun h ↦ ?_, hbef, hmono, henv⟩
  obtain ⟨h1, h2, -, h4, -⟩ := hX h
  exact ⟨h4, h1, h2⟩

/-- The prefix envelope of `DressedRun.prefixEnv` for the dressed prefix of a partial run. -/
private theorem chain_drive_man_dressed_aux_prefixEnv {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU0 : 0 < T'.slow k U) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∃ sv : ℝ, 0 < sv ∧
      (sv ≤ T'.slow k U → 1 ≤ sv ∧
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
          (T'.childC k (T'.ofSlow k s)) < 1) ∧
        overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1) ∧
      (∀ s ∈ Ico 0 (min (T'.slow k U) sv),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1) ∧
      MonotoneOn (fun s ↦ (T'.zOf k s).Φ) (Icc 0 (min (T'.slow k U) sv)) ∧
      ∀ s ∈ Icc 0 (min (T'.slow k U) sv), 0 ≤ (T'.zOf k s).Φ ∧ (T'.zOf k s).Φ ≤ 1.0015 * s ∧
        T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.zOf k s).C ∧
        (T'.zOf k s).C ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) +
          1.0015 * s ^ 2 / 2 + 0.01 * s :=
  (hrun.dressedRun hk Cg hS hwfk).prefixEnv hk hϖ hψ₀ hψ1 hΘ₀ hsvc U hU hU0 hU4 d hd1
    hbig hsmall hsol

/-- A dressed run keeps `C ≤ 3/5` up to slow time `1`. -/
theorem DressedRun.coast {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5 := by
  intro u hu hsl
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hCu : T'.childC k u = (T'.zOf k (T'.slow k u)).C := by
    change T'.childC k u = T'.childC k (T'.ofSlow k (T'.slow k u)); rw [hsof]
  have hsu0 : 0 ≤ T'.slow k u := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1])
  have hsuU : T'.slow k u ≤ T'.slow k U := by cas
  rcases eq_or_lt_of_le hsu0 with h0 | h0
  · have : u = T'.manStart (k + 1) := by grind
    rw [this, hR.childC_man (hu.1.trans (hu.2.trans hU.2))]
    have hX : TowerData.entryXOf (k + 1) ≤ 1 := by unfold TowerData.entryXOf; split_ifs <;> norm_num
    nlinarith
  · have hU0 : 0 < T'.slow k U := h0.trans_le hsuU
    obtain ⟨sv, _, hcr, -, -, henv⟩ := hR.prefixEnv hk hϖ
      hψ₀ hψ1 hΘ₀ hsvc U hU hU0 hU4 d hd1 hbig hsmall hsol
    have hssv : T'.slow k u ≤ sv := by grind
    have hmem : T'.slow k u ∈ Icc 0 (min (T'.slow k U) sv) := ⟨hsu0, le_min hsuU hssv⟩
    obtain ⟨-, -, -, hC⟩ := henv _ hmem
    have hX : T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
      unfold TowerData.entryXOf; split_ifs
      · simp
      · rw [mul_one]; exact hψ1
    rw [hCu]
    nlinarith [hsl, hsu0]

/-- The coast bound `C ≤ 3/5` up to slow time `1` for a partial run. -/
private theorem chain_drive_man_dressed_aux_coast {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5 :=
  (hrun.dressedRun hk Cg hS hwfk).coast hk hϖ hψ₀ hψ1 hΘ₀ hsvc U hU hU4 d hd1 hbig hsmall hsol

/-- On the manoeuvre the parent's gradient size stays within `0.0014` of its value at the start. -/
private theorem chain_drive_man_dressed_aux_Aratio {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.t k) U, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) -
      1| ≤ 0.0014 := by
  obtain ⟨hκ, hk, _, ht0D, _, htst, _, _, _, _, -, -, -, _, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hUI : U ∈ Icc (T.t k) t₁ := ⟨ht0D.le.trans hU.1, hU.2.trans htst⟩
  have hUts : U ≤ ts := hU.2
  obtain ⟨_, hfan, _, hτU, hA4c⟩ :=
    chain_drive_man_budget NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts helapsed hrec hms
        U hU hcapU hkhatU
  have hrecU : ∀ s ∈ Icc (T.t k) U, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s :=
    fun s hs ↦ hrec s ⟨hs.1, hs.2.trans hUts⟩
  obtain ⟨hwfU, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun U
      ⟨ht0D.trans_le hU.1, hUI.2⟩
    (fun s hs ↦ (hrecU s hs).2.1)
  have htk0 : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
  have hdiffU : DifferentiableAt ℝ T'.ψ U := by
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le hUI.2 with h1 | h1
    · rw [h1]; exact hd1
    · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (hc.differentiableOn (by norm_num) U ⟨htk0.le.trans hUI.1, h1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_lt_of_le htk0 hUI.1) h1)
  have hrunU : IsPartialRun T T' k c βnext U :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U hrun hSR.t_mono.monotoneOn hUI hdiffU
  have h := reduced_dressed_prefix_aux_eps1 Cg Cε T T' k hk hD.state c βnext U hrunU hU.1 hrecU
    hlevU hwfU hA4c hτU hfan
  intro u hu
  obtain ⟨h1, h2⟩ := h u hu
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · exact h1 (by omega)
  · exact (h2 hk2).trans (by norm_num)

/-- On the manoeuvre the cross level `khat` stays in `[0.991, 1.002]`. -/
private theorem chain_drive_man_dressed_aux_level {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s) (hms : T'.manStart (k + 1) ≤ ts)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.t k) U, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U, 0.991 ≤ T'.khat k u ∧ T'.khat k u ≤ 1.002 := by
  obtain ⟨hκ, hk, _, ht0D, _, htst, htInk1, _, _, hlay, -, -, -, hψ0, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hUI : U ∈ Icc (T.t k) t₁ := ⟨ht0D.le.trans hU.1, hU.2.trans htst⟩
  have hUts : U ≤ ts := hU.2
  obtain ⟨_, hfan, hlvl, hτU, hA4c⟩ :=
    chain_drive_man_budget NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts helapsed hrec hms
        U hU hcapU hkhatU
  have hrecU : ∀ s ∈ Icc (T.t k) U, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s :=
    fun s hs ↦ hrec s ⟨hs.1, hs.2.trans hUts⟩
  obtain ⟨hwfU, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun U
      ⟨ht0D.trans_le hU.1, hUI.2⟩
    (fun s hs ↦ (hrecU s hs).2.1)
  have htk0 : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
  have hdiffU : DifferentiableAt ℝ T'.ψ U := by
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le hUI.2 with h1 | h1
    · rw [h1]; exact hd1
    · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (hc.differentiableOn (by norm_num) U ⟨htk0.le.trans hUI.1, h1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_lt_of_le htk0 hUI.1) h1)
  have hrunU : IsPartialRun T T' k c βnext U :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U hrun hSR.t_mono.monotoneOn hUI hdiffU
  have h23 := reduced_dressed_prefix_aux_eps23 Cg Cε T T' k hk hD.state c βnext U hrunU
      hU.1 hrecU hψ0
    hlevU hwfU hA4c hτU hfan hlvl (fun u hu ↦ hcross u ⟨ht0D.le.trans hu.1, hu.2.trans hUts⟩)
  obtain ⟨hWf, -, -⟩ := chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hwf
  obtain ⟨-, -, -, -, -, -, -, hkm1, hkm2⟩ := hWf (T'.manStart (k + 1)) ⟨ht0D.le, le_min hms le_rfl⟩
  obtain ⟨-, -, hσ, -⟩ := WindowKit.child_coeff_band_aux_bg T' (k + 1) U U le_rfl
      (by rw [htInk1]; exact hUI.1)
  have hAms : 0 < T'.Agrad k (T'.manStart (k + 1)) := by
    obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
    have hA1 := (hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    rw [le_div_iff₀ (hlay k le_rfl).1] at hA1
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay k le_rfl).1) hA1
  have hkms : 0 < T'.khat k (T'.manStart (k + 1)) := by linarith
  have hϖ : T'.varpiS k = T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := rfl
  have hls : T'.levelScale k = Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) /
      (Real.sqrt (κ * T'.Aflat4 (k + 1)) * T'.khat k (T'.manStart (k + 1))) := by rfl
  intro u hu
  have hkey : T'.psi0 (k + 1) * T'.levelScale k * (T'.bg (k + 1) U).sigma κ *
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) / T'.varpiS k =
      T'.khat k u / T'.khat k (T'.manStart (k + 1)) := by
    have hkh : inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) =
        T'.khat k u := rfl
    rw [hkh, hls, hσ, hϖ]
    field_simp
  have h := h23 u hu
  simp only [] at h
  have he3 : |T'.khat k u / T'.khat k (T'.manStart (k + 1)) - 1| ≤ 0.0014 := by
    rw [← hkey]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · exact (h.1 (by omega)).2
    · exact (h.2 hk2).2.trans (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 he3
  have hq1 : 0.9986 * T'.khat k (T'.manStart (k + 1)) ≤ T'.khat k u := by
    have := (le_div_iff₀ hkms).1 (show 1 - 0.0014 ≤
        T'.khat k u / T'.khat k (T'.manStart (k + 1)) by linarith)
    linarith
  have hq2 : T'.khat k u ≤ 1.0014 * T'.khat k (T'.manStart (k + 1)) := by
    have := (div_le_iff₀ hkms).1 (show T'.khat k u / T'.khat k (T'.manStart (k + 1)) ≤
        1 + 0.0014 by linarith)
    linarith
  constructor <;> nlinarith

/-- A dressed run that has not crossed by `U` has used at most slow time `2.1`. -/
theorem DressedRun.cross21 {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hunc : ∀ s' ∈ Icc 0 (T'.slow k U),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) :
    T'.slow k U ≤ 2.1 := by
  obtain ⟨sv, σv, _, -, hinit, -, hsolF, hbef, hX, -⟩ :=
    hR.preCrossing hϖ hψ₀ hΘ₀ hsvc (by linarith) U hU d hd1 hsol
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hsv : T'.slow k U < sv := by grind
  have hmin : min (T'.slow k U) sv = T'.slow k U := min_eq_left hsv.le
  rw [hmin] at hsolF
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ by
    simp [TowerData.zOf, St.C]
  exact dressed_prefix_cross21 hψ₀ hψ1 hX01 hd1 heps hΛ hη hinit' hsolF.1 hsolF.2
    (fun s hs ↦ by rw [hzC]; exact hunc s hs)

/-- The crossing bound `slow ≤ 2.1` for a partial run that has not crossed. -/
private theorem chain_drive_man_dressed_aux_cross21 {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hunc : ∀ s' ∈ Icc 0 (T'.slow k U),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) :
    T'.slow k U ≤ 2.1 :=
  (hrun.dressedRun hk Cg hS hwfk).cross21 hk hϖ hψ₀ hψ1 hΘ₀ hsvc U hU d hd1 hbig hsmall hsol hunc

/-- `sin x / x ≥ 0.9999` for `0 < x ≤ 1/100`. -/
private theorem chain_drive_man_dressed_aux_floorCap_aux_sinc {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1 / 100) :
    0.9999 ≤ Real.sin x / x := by
  rw [le_div_iff₀ hx]
  have hsg := Real.sin_gt_sub_cube hx
  have hx01 : x ≤ 0.01 := by norm_num at hx1 ⊢; linarith
  have h3 : x ^ 3 ≤ 1 / 10000 * x := by
    have h2 := mul_le_mul hx01 hx01 hx.le (by norm_num : (0 : ℝ) ≤ 0.01)
    nlinarith [h2, hx]
  linarith [hsg, h3]

/-- After the crossing a dressed run keeps `C ≥ psi0 / tan psi0` and `Φ ≥ 1`, and during the
manoeuvre `|C| ≤ 6.3` and `C ≥ -1`. -/
theorem DressedRun.childC_floor_abs_le {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1))))
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hlenU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → 1.8990 ≤ sv → T'.slow k U - sv ≤ 1.921) :
    (∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u ∧
      1 ≤ (T'.zOf k (T'.slow k u)).Φ) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 63 / 10) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, -1 ≤ T'.childC k u) := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hCu : ∀ u, T'.childC k u = (T'.zOf k (T'.slow k u)).C := fun u ↦ by
    change T'.childC k u = T'.childC k (T'.ofSlow k (T'.slow k u)); rw [hsof]
  have hsu : ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ∈ Icc 0 (T'.slow k U) := fun u hu ↦
    ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1]),
     by rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hψhalf : T'.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hψ01 : T'.psi0 (k + 1) ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := by
    have h1 := c.lo; have h2 := c.le
    rw [flatScheme.u0_eq] at h1; rw [flatScheme.Dhi_eq] at h2
    exact ⟨by linarith, h2⟩
  obtain ⟨sv, σv, hpos, hreal, hinit, hflat, hsolF, hbef, hX, hunc⟩ :=
    hR.preCrossing hϖ hψ₀ hΘ₀ hsvc hψhalf U hU d hd1 hsol
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  obtain ⟨htanpos, htan1, htan2⟩ := excursion_le_aux_tan (T'.psi0 (k + 1)) hψ₀ hψ01
  have hm1 : T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ 1 := (div_le_one htanpos).2 htan1
  have hm0 : 0.9999 ≤ T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := by
    rw [le_div_iff₀ htanpos]; linarith [htan2]
  have hmpos : 0 < T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := div_pos hψ₀ htanpos
  have hslU0 : 0 ≤ T'.slow k U := (hsu U ⟨hU.1, le_rfl⟩).1
  rcases eq_or_lt_of_le hslU0 with hU0 | hU0
  · have honly : ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u = 0 ∧
        T'.childC k u = TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := by
      intro u hu
      have hs0 : T'.slow k u = 0 := le_antisymm (hU0 ▸ (hsu u hu).2) (hsu u hu).1
      have hu' : u = T'.manStart (k + 1) := by grind
      exact ⟨hs0, by rw [hu']; exact hR.childC_man (hU.1.trans hU.2)⟩
    have hX1 : 0 ≤ TowerData.entryXOf (k + 1) ∧ TowerData.entryXOf (k + 1) ≤ 1 := by
      unfold TowerData.entryXOf; split_ifs <;> norm_num
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exfalso
      obtain ⟨s', hs', hβ⟩ := hex
      rw [(honly u hu).1] at hs'
      have : s' = 0 := le_antisymm hs'.2 hs'.1
      rw [this] at hβ
      unfold overTilt flatControl at hβ
      rw [ReducedSystem.flatStep_of_nonpos 0 le_rfl, mul_zero,
          Real.tan_zero, mul_zero, zero_div] at hβ
      exact zero_ne_one hβ
    · have hXψ : 0 ≤ TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) ∧
          TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) ≤ 1 :=
        ⟨mul_nonneg hX1.1 hψ₀.le, (mul_le_of_le_one_left hψ₀.le hX1.2).trans (by linarith)⟩
      rw [(honly u hu).2, abs_le]; constructor <;> linarith [hXψ.1, hXψ.2]
    · have hXψ : 0 ≤ TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := mul_nonneg hX1.1 hψ₀.le
      rw [(honly u hu).2]; linarith [hXψ]
  have hT0 : 0 < min (T'.slow k U) sv := lt_min hU0 hpos
  have hT4 : min (T'.slow k U) sv ≤ 4 := (min_le_left _ _).trans hU4
  obtain ⟨-, -, -, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ hη hT0 hT4 hinit'
    hsolF.1 hsolF.2
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ rfl
  have hX1 : T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := hX01.2
  have hβC : ∀ s, 1 ≤ s → overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
      1 → T'.childC k (T'.ofSlow k s) < 1 := by
    intro s hs1 hβ
    unfold overTilt flatControl at hβ
    rw [ReducedSystem.flatStep_of_one_le s hs1, mul_one, div_lt_one hψ₀] at hβ
    by_contra hge
    have : T'.psi0 (k + 1) ≤ T'.childC k (T'.ofSlow k s) * Real.tan (T'.psi0 (k + 1)) := by
      calc T'.psi0 (k + 1) ≤ Real.tan (T'.psi0 (k + 1)) := htan1
        _ = 1 * Real.tan (T'.psi0 (k + 1)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_gt hge) htanpos.le
    linarith
  rcases lt_or_ge (T'.slow k U) sv with hUsv | hsvU
  · have huncA := hunc hUsv
    have hm : min (T'.slow k U) sv = T'.slow k U := min_eq_left hUsv.le
    rw [hm] at henv
    have hbounds : ∀ u ∈ Icc (T'.manStart (k + 1)) U, -0.04 ≤ T'.childC k u ∧
        T'.childC k u ≤ 1 := by
      intro u hu
      obtain ⟨-, -, hlo, hhi⟩ := henv _ (hsu u hu)
      rw [hCu u]
      refine ⟨by linarith [hlo, (hsu u hu).1, (hsu u hu).2, hU4, hX01.1], ?_⟩
      rcases le_or_gt (T'.slow k u) 1 with h1 | h1
      · have ht2 : T'.slow k u ^ 2 ≤ 1 := pow_le_one₀ (hsu u hu).1 h1
        linarith [hhi, ht2, hX1, h1, (hsu u hu).1]
      · rw [hzC, hsof]
        have := hβC (T'.slow k u) h1.le (huncA _ (hsu u hu))
        rw [hsof] at this; exact this.le
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exfalso
      obtain ⟨s', hs', hβ⟩ := hex
      have := huncA s' ⟨hs'.1, hs'.2.trans (hsu u hu).2⟩
      linarith
    · obtain ⟨h1, h2⟩ := hbounds u hu; rw [abs_le]; constructor <;> linarith
    · linarith [(hbounds u hu).1]
  · obtain ⟨hb1, hb2, -, hsv1, hσeq, ⟨R, hRx, hRsv⟩, -, -⟩ := hX hsvU
    have hm : min (T'.slow k U) sv = sv := min_eq_right hsvU
    rw [hm] at henv hsolF
    have hCsv : (T'.zOf k sv).C = T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := by
      have h := hb2
      unfold overTilt flatControl at h
      rw [ReducedSystem.flatStep_of_one_le sv hsv1, mul_one] at h
      rw [hzC, eq_div_iff htanpos.ne']
      field_simp at h; linarith
    have hsv139 : 1.39 ≤ sv := by
      obtain ⟨-, -, -, hhi⟩ := henv sv ⟨hpos.le, le_rfl⟩
      rw [hCsv] at hhi
      by_contra hlt
      have hlt' : sv < 1.39 := lt_of_not_ge hlt
      have hsq : sv ^ 2 ≤ 1.39 ^ 2 := pow_le_pow_left₀ hpos.le hlt'.le 2
      linarith [hm0, hX1, hpos, hhi, hsq]
    obtain ⟨-, _, -, hcore, -, hcoast⟩ :=
      ReducedSystem.flat_preCrossingRun_exists_dressed_env_aux hψ₀ hψ1 hX01 heps hΛ hη hsv1
      (hsvU.trans hU4) hinit' hsolF.1 hsolF.2
    have hsinc : 0.9999 ≤ Real.sin (T'.psi0 (k + 1)) / T'.psi0 (k + 1) :=
      chain_drive_man_dressed_aux_floorCap_aux_sinc hψ₀ hψ1
    have hΦ1 : 0 ≤ (T'.zOf k 1).Φ := (hcore 1 ⟨zero_le_one, hsv1⟩).1
    have hΦsv_lo : 0.38 ≤ (T'.zOf k sv).Φ := by
      have h := (hcoast sv ⟨hsv1, le_rfl⟩).1
      generalize hA : Real.sin (T'.psi0 (k + 1)) / T'.psi0 (k + 1) = A at h hsinc
      rw [mul_assoc] at h
      have hprod : 0.9985 * (0.9999 * 0.39) ≤ 0.9985 * (A * (sv - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsinc (show (0.39 : ℝ) ≤ sv - 1 by linarith [hsv139]) (by norm_num)
          (by linarith [hsinc])) (by norm_num : (0 : ℝ) ≤ 0.9985)
      linarith [hprod, hΦ1, h]
    have hηsv : |d.η sv (T'.zOf k sv).C| ≤ 0.00232 := by
      unfold ReducedSystem.Dressing.η
      rw [hCsv]
      have h1 : |d.Λ sv * (T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)))| ≤ 0.00032 * 1 := by
        rw [abs_mul, abs_of_pos hmpos]; exact mul_le_mul (hΛ sv) hm1 hmpos.le
            (by norm_num : (0 : ℝ) ≤ 0.00032)
      exact (abs_add_le _ _).trans (by linarith [hη sv])
    have hΦsv_pos : 0 < (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
      rw [hRx, hRsv]; have := neg_abs_le (d.η sv (T'.zOf k sv).C); linarith
    obtain ⟨hsvI, hσI⟩ := dressed_cert hlw k hk hbox d hd1 hbig hsmall R hΦsv_pos
    rw [hRsv] at hsvI; rw [hRx, hRsv, ← hσeq] at hσI
    have hΦsv : 1.39 ≤ (T'.zOf k sv).Φ ∧ (T'.zOf k sv).Φ ≤ 1.42 := by
      have hdef : σv = ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) * Real.tan (T'.psi0 (k + 1)) /
          T'.psi0 (k + 1) := by
        cas
      have hq : ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) =
          σv * (T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1))) := by
        rw [hdef]; field_simp
      have hab := abs_le.mp hηsv
      generalize hM : T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) = m at hq hm0 hm1
      generalize hE : d.η sv (T'.zOf k sv).C = e at hq hab
      have hlo : 1.3965 * 0.9999 ≤ σv * m :=
        mul_le_mul hσI.1 hm0 (by norm_num) (by linarith [hσI.1])
      have hhi : σv * m ≤ 1.4112 * 1 := mul_le_mul hσI.2 hm1 (by linarith) (by norm_num)
      constructor <;> linarith [hlo, hhi, hab.1, hab.2, hq]
    have hσ0 : 0 ≤ σv := by linarith [hσI.1]
    have hpost : ∀ s ∈ Icc sv (T'.slow k U), (T'.zOf k sv).C ≤ (T'.zOf k s).C ∧
        (T'.zOf k sv).Φ ≤ (T'.zOf k s).Φ ∧
        (T'.zOf k s).C ≤ (T'.zOf k sv).C + ((T'.zOf k sv).Φ + 0.0043) * (s - sv) +
          0.6765 * (s - sv) ^ 2 := by
      rcases eq_or_lt_of_le hsvU with heq | hlt
      · intro s hs
        have : s = sv := le_antisymm (heq ▸ hs.2) hs.1
        subst this
        refine ⟨le_rfl, le_rfl, ?_⟩
        simp only [sub_self, mul_zero, zero_pow two_ne_zero, add_zero, le_refl]
      · have hyc : ContinuousOn (T'.zOf k) (Icc sv (T'.slow k U)) := hsol.1.mono
            (Icc_subset_Icc_left hpos.le)
        have hyd : ∀ s ∈ Ioo sv (T'.slow k U), HasDerivAt (T'.zOf k)
            (ReducedSystem.dressedRsField (T'.psi0 (k + 1)) d s
              (ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv (fun s' ↦
                T'.childC k (T'.ofSlow k s')) s)
              (T'.zOf k s)) s := by
          intro s hs
          have h := hsol.2 s ⟨hpos.trans hs.1, hs.2⟩
          have e := hreal s ⟨(hpos.trans hs.1).le, hs.2.le⟩
          simp only at h
          rwa [e] at h
        have hmon := dressed_post_monotone (T'.psi0 (k + 1)) σv c.D sv (T'.slow k U) hψ₀ hψhalf
            hσ0 d heps hΛ hη
          (T'.zOf k sv) (by rw [hCsv]; exact hmpos) (by rw [hCsv]; exact hm1) (by linarith [hΦsv.1])
            (T'.zOf k) rfl hyc
          (fun s' ↦ T'.childC k (T'.ofSlow k s')) (fun _ _ ↦ rfl) hyd
        have hfloor : ∀ s ∈ Icc sv (T'.slow k U), T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤
            (T'.zOf k s).C :=
          fun s hs ↦ hCsv ▸ (hmon s hs).1
        have hcap7 : ∀ s ∈ Icc sv (T'.slow k U), |(T'.zOf k s).C| ≤ 7 := by
          intro s hs
          have hu : T'.ofSlow k s ∈ Icc (T'.manStart (k + 1)) U := by
            constructor
            · unfold TowerData.ofSlow; exact le_add_of_nonneg_right
                  (div_nonneg (hpos.le.trans hs.1) hϖ.le)
            · have := hsof U
              calc T'.ofSlow k s ≤ T'.ofSlow k (T'.slow k U) := by
                    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hs.2 hϖ.le]
                _ = U := this
          have := hcapU _ hu
          rwa [hCu, show T'.slow k (T'.ofSlow k s) = s from by
            rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring] at this
        have hcapL := dressed_post_cap (T'.psi0 (k + 1)) σv c.D sv (T'.slow k U) hψ₀ hψ01
            ⟨hσ0, hσI.2⟩ hD hpos hlt d
          heps hΛ hη (T'.zOf k) hyc (fun s' ↦ T'.childC k (T'.ofSlow k s')) (fun _ _ ↦ rfl)
            hyd hfloor hcap7
        exact fun s hs ↦ ⟨(hmon s hs).1, (hmon s hs).2, (hcapL s hs).2⟩
    have hlen : T'.slow k U - sv ≤ 1.921 := hlenU sv ⟨hpos, hb1, hb2⟩ hsvI.1
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨s', hs', hβ⟩ := hex
      have hs'sv : sv ≤ s' := by
        by_contra hlt
        have := hb1 s' ⟨hs'.1, lt_of_not_ge hlt⟩
        linarith
      have hsvs : sv ≤ T'.slow k u := hs'sv.trans hs'.2
      obtain ⟨h1, h2, -⟩ := hpost _ ⟨hsvs, (hsu u hu).2⟩
      rw [hCu u]
      exact ⟨hCsv ▸ h1, by linarith [h2, hΦsv.1]⟩
    · rw [hCu u]
      rcases le_or_gt (T'.slow k u) sv with hle | hgt
      · obtain ⟨-, -, hlo, hhi⟩ := henv _ ⟨(hsu u hu).1, hle⟩
        rw [abs_le]
        have ht2 : T'.slow k u ^ 2 ≤ 1.9087 ^ 2 :=
          pow_le_pow_left₀ (hsu u hu).1 (hle.trans hsvI.2) 2
        constructor <;> linarith [(hsu u hu).1, hle, hsvI.2, hX01.1, hX1, hlo, hhi, ht2]
      · obtain ⟨h1, -, h3⟩ := hpost _ ⟨hgt.le, (hsu u hu).2⟩
        have hd0 : 0 ≤ T'.slow k u - sv := by linarith
        have hd1 : T'.slow k u - sv ≤ 1.921 := by linarith [(hsu u hu).2]
        rw [hCsv] at h1 h3
        rw [abs_le]
        constructor
        · linarith [hmpos]
        · have hp1 : ((T'.zOf k sv).Φ + 0.0043) * (T'.slow k u - sv) ≤ 1.4243 * 1.921 :=
            mul_le_mul (by linarith [hΦsv.2]) hd1 hd0 (by norm_num)
          have hp2 : (T'.slow k u - sv) ^ 2 ≤ 1.921 ^ 2 := pow_le_pow_left₀ hd0 hd1 2
          linarith [hm1, hp1, hp2, h3]
    · rw [hCu u]
      rcases le_or_gt (T'.slow k u) sv with hle | hgt
      · obtain ⟨-, -, hlo, -⟩ := henv _ ⟨(hsu u hu).1, hle⟩
        linarith [(hsu u hu).1, hle, hsvI.2, hX01.1, hlo]
      · obtain ⟨h1, -, -⟩ := hpost _ ⟨hgt.le, (hsu u hu).2⟩
        rw [hCsv] at h1; linarith [hmpos]

/-- The floor and cap of the child tilt on the manoeuvre of a partial run: `C ≥ psi0 / tan psi0` and
`Φ ≥ 1` after the crossing, `|C| ≤ 32/5` and `C ≥ -1`. -/
private theorem chain_drive_man_dressed_aux_floorCap {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1))))
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hovU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k U ≤ sv + c.D + 1 / 20) :
    (∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u ∧
      1 ≤ (T'.zOf k (T'.slow k u)).Φ) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 32 / 5) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, -1 ≤ T'.childC k u) := by
  have hlenU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → 1.8990 ≤ sv →
      T'.slow k U - sv ≤ 1.921 := by
    intro sv hsv _
    have h2 := c.le
    rw [flatScheme.Dhi_eq] at h2
    linarith [hovU sv hsv]
  obtain ⟨h1, h2, h3⟩ := (hrun.dressedRun hk Cg hS hwfk).childC_floor_abs_le hk hϖ hψ₀ hψ1 hΘ₀
      hsvc U hU hU4 d hd1
    hbig hsmall hsol hlw hbox hcapU hlenU
  exact ⟨h1, fun u hu ↦ (h2 u hu).trans (by norm_num), h3⟩

/-- The bundled drive facts on the manoeuvre: the dressed equation, a differentiable excursion with
slope at most `50 psi0`, and the parent's vorticity at most `2.8 sqrt (κ A_k)`. -/
private theorem chain_drive_man_dressed_aux_bundle {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (hwfU : (T'.bg k U).WellFormed)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ U → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1))))
    (hcap : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 32 / 5)
    (hS21 : (∀ s' ∈ Icc 0 (T'.slow k U),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
        T'.slow k U ≤ 2.1)
    (hΩms : T'.Omega k (T'.manStart (k + 1)) = 0) (hκA : 0 < κ * T'.Agrad k (T'.manStart (k + 1)))
    (hfloor : ∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u ∧
      1 ≤ (T'.zOf k (T'.slow k u)).Φ) :
    ∃ ψref pe : ℝ → ℝ,
      ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) U, T'.ψ t' = ψref t' + pe (T'.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.slow k U), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.slow k U), DifferentiableAt ℝ pe s ∧ |deriv pe s| ≤ 50 * T'.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) U,
        T'.Omega k u ≤ 2.8 * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))) := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hslof : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsu : ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ∈ Icc 0 (T'.slow k U) := fun u hu ↦
    ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1]),
     by rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hofI : ∀ s ∈ Icc 0 (T'.slow k U), T'.ofSlow k s ∈ Icc (T'.manStart (k + 1)) U := by
    intro s hs
    constructor
    · unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs.1 hϖ.le)
    · calc T'.ofSlow k s ≤ T'.ofSlow k (T'.slow k U) := by
            unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hs.2 hϖ.le]
        _ = U := hsof U
  have hψhalf : T'.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hψ01 : T'.psi0 (k + 1) ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  have hψpi : T'.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hD : 1 / 5 ≤ c.D ∧ c.D ≤ 1.60 := by
    have h1 := c.lo; have h2 := c.le
    rw [flatScheme.u0_eq] at h1; rw [flatScheme.Dhi_eq] at h2
    exact ⟨by norm_num at h1 ⊢; linarith, h2⟩
  have hD' : 0 < c.D ∧ c.D ≤ 1.60 := ⟨by linarith [hD.1], hD.2⟩
  obtain ⟨htanpos, htan1, htan2⟩ := excursion_le_aux_tan (T'.psi0 (k + 1)) hψ₀ hψ01
  set m : ℝ := T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) with hmdef
  have hm1 : m ≤ 1 := (div_le_one htanpos).2 htan1
  have hm0 : 0.9999 ≤ m := by rw [hmdef, le_div_iff₀ htanpos]; linarith [htan2]
  have hmpos : 0 < m := div_pos hψ₀ htanpos
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ rfl
  have hzΦ : ∀ s, (T'.zOf k s).Φ = (T'.Omega k (T'.ofSlow k s) - T'.Omega k (T'.manStart (k + 1))) /
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := fun s ↦ rfl
  have hmst1 : T'.manStart (k + 1) ≤ t₁ := hU.1.trans hU.2
  have hZ : 0.007029 ≤ flatZ := le_trans (by norm_num) hlw.undressed.Z_mem.1
  have hsq : 0 < Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := Real.sqrt_pos.2 hκA
  set S := T'.slow k U
  have hS0 : 0 ≤ S := (hsu U ⟨hU.1, le_rfl⟩).1
  have htkms : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hUI : U ∈ Icc (T.t k) t₁ := ⟨htkms.le.trans hU.1, hU.2⟩
  have hdiffU : DifferentiableAt ℝ T'.ψ U := by
    have htk0 : 0 < T.t k := by
      rw [← hS.1.t_zero]
      exact hS.1.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
        (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
    obtain ⟨-, hd1', -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le hU.2 with hx1 | hx1
    · rw [hx1]; exact hd1'
    · have h1 : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (h1.differentiableOn (by norm_num) U ⟨htk0.le.trans hUI.1, hx1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_lt_of_le htk0 hUI.1) hx1)
  have hrunU : IsPartialRun T T' k c βnext U :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U hrun hS.1.t_mono.monotoneOn hUI hdiffU
  have hUU : U ∈ Icc (T'.manStart (k + 1)) U := ⟨hU.1, le_rfl⟩
  obtain ⟨-, ψref, peR, Cx, SD, hψref0, hψref', -, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hmst1
  have hpe0 := lever_tilt_eq_excursion_aux_hpe T T' k c βnext U hrunU hU.1 hψ₀ hψpi
  obtain ⟨-, -, -, hτeq⟩ := lever_tilt_eq_excursion T T' k hk c βnext U hrunU Cg hS hwfU hpe0
  have hτ : ∀ t' ∈ Icc (T'.manStart (k + 1)) U, T'.tauTilt k t' = T'.ψ t' - ψref t' :=
    hτeq hU.1 ψref hψref0 (fun t' ht' ↦
      (hψref' t' ⟨ht'.1, ht'.2.trans hU.2⟩).mono (Icc_subset_Icc_right hU.2))
  obtain ⟨sv, σv, hpos, hreal, hinit, _, hsolF, _, hX, hunc⟩ :=
    dressed_prefix_is_preCrossing T T' k hk c βnext
    U hrunU Cg hS hwfU hϖ hψ₀ hΘ₀ hsvc hψhalf U hUU d hd1 hsol
  set g : ℝ → ℝ := fun s ↦ (T'.zOf k s).Φ + d.η s (T'.zOf k s).C with hg
  set Cf : ℝ → ℝ := fun s' ↦ T'.childC k (T'.ofSlow k s')
  set Cext : ℝ → ℝ := fun s ↦ if s ≤ S then Cf s else max m (Cf S + g S * (s - S)) with hCext
  set σv' : ℝ := if S < sv then 0 else σv with hσv'
  set pe : ℝ → ℝ := fun s ↦
      T'.psi0 (k + 1) * ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv' c.D sv
        Cext s with hpe
  have hCext_le : ∀ s, s ≤ S → Cext s = Cf s := fun s hs ↦ by simp only [hCext, ite_eq_left hs]
  have hCd : ∀ s ∈ Ioo 0 S, HasDerivAt (fun s' ↦ (T'.zOf k s').C) (g s) s :=
    fun s hs ↦ (hasDerivAt_pi.1 (hsol.2 s hs)) 0
  have hpeq : ∀ s ∈ Icc 0 S, pe s = T'.tauTilt k (T'.ofSlow k s) := by
    intro s hs
    have h1 : ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv' c.D sv Cext s =
        ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv Cf s := by
      unfold ReducedSystem.flatRealizedControl
      by_cases hsv : s ≤ sv
      · rw [ite_eq_left hsv, ite_eq_left hsv]
      · have hσ : σv' = σv := by
          simp only [hσv']; exact ite_eq_right (by push Not at hsv; push Not; linarith [hs.2])
        rw [ite_eq_right hsv, ite_eq_right hsv, hσ, hCext_le s hs.2]
    simp only [hpe]
    rw [h1, ← hreal s hs]
    field_simp
  have hXc : sv ≤ S → 1 ≤ sv ∧ (T'.zOf k sv).C = m ∧ 1 ≤ (T'.zOf k sv).Φ ∧ (T'.zOf k sv).Φ ≤ 1.42 ∧
      0 ≤ σv ∧ σv ≤ 1.4112 ∧ sv ≤ 1.9087 ∧
      (∀ s ∈ Icc sv S, m ≤ (T'.zOf k s).C ∧ 1 ≤ (T'.zOf k s).Φ ∧ (T'.zOf k s).C ≤ 32 / 5) ∧
      (∀ s ∈ Ioo sv S, HasDerivAt (T'.zOf k) (ReducedSystem.dressedRsField (T'.psi0 (k + 1)) d s
        (ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv Cf s) (T'.zOf k s)) s) := by
    intro hsvS
    obtain ⟨_, hb2, -, hsv1, hσeq, ⟨R, hRx, hRsv⟩, -, -⟩ := hX hsvS
    have hCsv : (T'.zOf k sv).C = m := by
      have h := hb2
      unfold overTilt flatControl at h
      rw [ReducedSystem.flatStep_of_one_le sv hsv1, mul_one] at h
      rw [hzC, hmdef, eq_div_iff htanpos.ne']
      field_simp at h; linarith
    obtain ⟨-, -, -, -, -, hσpos, -, -⟩ := stretch_bound_run_aux hbox d hd1 heps hΛ hη R
    have hΦsv_pos : 0 < (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
      unfold ReducedSystem.dressedCoastSigma at hσpos
      rw [mul_div_assoc] at hσpos
      exact (pos_iff_pos_of_mul_pos hσpos).2 (div_pos htanpos hψ₀)
    obtain ⟨hsvI, hσI⟩ := dressed_cert hlw k hk hbox d hd1 hbig hsmall R hΦsv_pos
    rw [hRsv] at hsvI; rw [hRx, hRsv, ← hσeq] at hσI
    have hηsv : |d.η sv (T'.zOf k sv).C| ≤ 0.00232 := by
      unfold ReducedSystem.Dressing.η
      rw [hCsv]
      have h1 : |d.Λ sv * m| ≤ 0.00032 * 1 := by
        rw [abs_mul, abs_of_pos hmpos]; exact mul_le_mul (hΛ sv) hm1 hmpos.le
            (by norm_num : (0 : ℝ) ≤ 0.00032)
      exact (abs_add_le _ _).trans (by linarith [hη sv])
    have hΦsv : 1 ≤ (T'.zOf k sv).Φ ∧ (T'.zOf k sv).Φ ≤ 1.42 := by
      have hq : ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) = σv * m := by
        rw [hσeq]; unfold ReducedSystem.dressedCoastSigma; rw [hCsv, hmdef]; field_simp
      have hab := abs_le.mp hηsv
      generalize hE : d.η sv (T'.zOf k sv).C = e at hq hab
      have hlo : 1.3965 * 0.9999 ≤ σv * m :=
        mul_le_mul hσI.1 hm0 (by norm_num) (by linarith [hσI.1])
      have hhi : σv * m ≤ 1.4112 * 1 := mul_le_mul hσI.2 hm1 hmpos.le (by linarith [hσI.1])
      constructor <;> linarith [hlo, hhi, hab.1, hab.2, hq]
    refine ⟨hsv1, hCsv, hΦsv.1, hΦsv.2, by linarith [hσI.1], hσI.2, hsvI.2,
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hu := hofI s ⟨hpos.le.trans hs.1, hs.2⟩
      have hfl := hfloor _ hu ⟨sv, ⟨hpos.le, by rw [hslof]; exact hs.1⟩, hb2⟩
      rw [hslof] at hfl
      refine ⟨hfl.1, hfl.2, ?_⟩
      rw [hzC]; exact (abs_le.mp (hcap _ hu)).2
    · have h := hsol.2 s ⟨hpos.trans hs.1, hs.2⟩
      have e := hreal s ⟨(hpos.trans hs.1).le, hs.2.le⟩
      simp only at h
      rwa [e] at h
  have hΦle : ∀ s ∈ Icc 0 S, (T'.zOf k s).Φ ≤ 2.75 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hzΦ]; unfold TowerData.ofSlow; rw [zero_div, add_zero,
          hΩms, sub_self, zero_div]; norm_num
    rcases le_or_gt s sv with hle | hgt
    · have hT0 : 0 < min S sv := lt_min (h0.trans_le hs.2) hpos
      have hT4 : min S sv ≤ 4 := (min_le_left _ _).trans hU4
      have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
          T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
        have hX1 : 0 ≤ TowerData.entryXOf (k + 1) ∧ TowerData.entryXOf (k + 1) ≤ 1 := by
          unfold TowerData.entryXOf; split_ifs <;> norm_num
        exact ⟨mul_nonneg hψ₀.le hX1.1, by nlinarith [hX1.2, hψ₀]⟩
      have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
      have hinit' : T'.zOf k 0 = rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
          (T'.growth (k + 1) (T'.manStart (k + 1)))
          (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
            T'.growth (k + 1) (T'.manStart (k + 1)) *
            T'.growth (k + 1) (T'.manStart (k + 1))) := by
        rw [div_mul_cancel₀ _ hΘne]; exact hinit
      obtain ⟨-, -, -, henv⟩ :=
        ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ
          hη hT0 hT4 hinit'
        hsolF.1 hsolF.2
      obtain ⟨-, hΦhi, -, -⟩ := henv s ⟨hs.1, le_min hs.2 hle⟩
      have hs21 : s ≤ 2.1 := by
        rcases lt_or_ge S sv with hSlt | hSge
        · exact hs.2.trans (hS21 (hunc hSlt))
        · linarith [(hXc hSge).2.2.2.2.2.2.1]
      linarith
    · obtain ⟨hsv1, hCsv, hΦ1, hΦ2, hσ0, hσ1, -, hpost, hyd⟩ := hXc (hgt.le.trans hs.2)
      exact dressed_post_clock (T'.psi0 (k + 1)) σv c.D sv S hψ₀ hψ1 ⟨hσ0, hσ1⟩ hD' hsv1
          (hgt.trans_le hs.2) d heps hΛ hη
        (T'.zOf k) (hsol.1.mono (Icc_subset_Icc_left hpos.le)) Cf (fun _ _ ↦ rfl) hyd
          hCsv ⟨hΦ1, hΦ2⟩
        (fun s' hs' ↦ (hpost s' hs').2.2) s ⟨hgt.le, hs.2⟩
  have hgb : ∀ s ∈ Icc sv S, 0 < g s ∧ |g s| ≤ 2.76 := by
    intro s hs
    have hsvS : sv ≤ S := hs.1.trans hs.2
    obtain ⟨-, -, -, -, -, -, -, hpost, -⟩ := hXc hsvS
    obtain ⟨hCm, hΦ1, hC64⟩ := hpost s hs
    have hΦ := hΦle s ⟨hpos.le.trans hs.1, hs.2⟩
    have h1 : |d.Λ s * (T'.zOf k s).C| ≤ 0.00032 * (32 / 5) := by
      rw [abs_mul]; exact mul_le_mul (hΛ s) (abs_le.2 ⟨by linarith, hC64⟩)
          (abs_nonneg _) (by norm_num)
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp (hη s)
    simp only [hg, ReducedSystem.Dressing.η]
    constructor
    · linarith [h2.1, h3.1]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hCext_d : ∀ s ∈ Icc sv S, HasDerivAt Cext (g s) s := by
    intro s hs
    have hs0 : 0 < s := hpos.trans_le hs.1
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hev : Cext =ᶠ[𝓝 s] fun s' ↦ (T'.zOf k s').C := by
        filter_upwards [Iic_mem_nhds hlt] with s' hs' using hCext_le s' hs'
      exact (hCd s ⟨hs0, hlt⟩).congr_of_eventuallyEq hev
    · have hsvS : sv ≤ S := heq ▸ hs.1
      have hS0' : 0 < S := heq ▸ hs0
      rw [heq]
      have hxc : ContinuousWithinAt (T'.zOf k) (Icc 0 S) S := hsol.1 S ⟨hS0, le_rfl⟩
      have hL : HasDerivWithinAt (fun s' ↦ (T'.zOf k s').C) (g S) (Iic S) S := by
        have hdiff : DifferentiableOn ℝ (fun s' ↦ (T'.zOf k s').C) (Ioo 0 S) := fun t ht ↦
          (hCd t ht).differentiableAt.differentiableWithinAt
        have hcont : ContinuousWithinAt (fun s' ↦ (T'.zOf k s').C) (Ioo 0 S) S :=
          (((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc).mono Ioo_subset_Icc_self
        have hmem : Ioo 0 S ∈ nhdsWithin S (Iio S) := Ioo_mem_nhdsLT hS0'
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
        have hd1' := hd1
        obtain ⟨-, -, -, hΛc, hηc⟩ := hd1'
        have hgc : ContinuousWithinAt g (Icc 0 S) S := by
          have hC : ContinuousWithinAt (fun s' ↦ (T'.zOf k s').C) (Icc 0 S) S :=
            ((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc
          have hΦ : ContinuousWithinAt (fun s' ↦ (T'.zOf k s').Φ) (Icc 0 S) S :=
            ((continuous_apply 1).continuousAt).comp_continuousWithinAt hxc
          simp only [hg, ReducedSystem.Dressing.η]
          exact hΦ.add (((hΛc.continuous.continuousAt).continuousWithinAt.mul hC).add
            (hηc.continuous.continuousAt).continuousWithinAt)
        have h1 : Filter.Tendsto g (nhdsWithin S (Iio S)) (nhds (g S)) := by
          have h2 := (hgc.mono Ioo_subset_Icc_self).tendsto
          rwa [nhdsWithin_Ioo_eq_nhdsLT hS0'] at h2
        refine h1.congr' ?_
        filter_upwards [hmem] with t ht using ((hCd t ht).deriv).symm
      have hL' : HasDerivWithinAt Cext (g S) (Iic S) S :=
        hL.congr (fun s' hs' ↦ hCext_le s' hs') (hCext_le S le_rfl)
      have hmS : m ≤ Cf S := ((hXc hsvS).2.2.2.2.2.2.2.1 S ⟨hsvS, le_rfl⟩).1
      have hgS : 0 < g S := (hgb S ⟨hsvS, le_rfl⟩).1
      have hR0 : HasDerivAt (fun s' ↦ Cf S + g S * (s' - S)) (g S) S := by
        have h := (((hasDerivAt_id S).sub_const S).const_mul (g S)).const_add (Cf S)
        simpa using h
      have hR' : HasDerivWithinAt Cext (g S) (Ici S) S := by
        refine hR0.hasDerivWithinAt.congr (fun s' hs' ↦ ?_) ?_
        · rcases eq_or_lt_of_le (show S ≤ s' from hs') with h | h
          · rw [← h, hCext_le S le_rfl, sub_self, mul_zero, add_zero]
          · simp only [hCext, ite_eq_right (not_le.2 h)]
            exact max_eq_right (by nlinarith [hmS, hgS, h, mul_pos hgS (sub_pos.2 h)])
        · rw [hCext_le S le_rfl, sub_self, mul_zero, add_zero]
      exact (hL'.union hR').hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  refine ⟨ψref, pe, hψref0, hψref', ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    rw [hpeq _ (hsu t' ht'), hsof, hτ t' ht']; ring
  · intro s hs
    have hσb : 0 ≤ σv' ∧ σv' ≤ 1.4112 := by
      simp only [hσv']; split_ifs with h
      · norm_num
      · have := hXc (le_of_not_gt h); exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    have hflC : ∀ s', sv ≤ s' → T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ Cext s' := by
      intro s' hs'
      by_cases h : s' ≤ S
      · rw [hCext_le s' h]; exact ((hXc (hs'.trans h)).2.2.2.2.2.2.2.1 s' ⟨hs', h⟩).1
      · simp only [hCext, ite_eq_right h]; exact le_max_left _ _
    exact excursion_le (T'.psi0 (k + 1)) c.D sv σv' hψ₀ hψ01 hD' Cext hσb hflC s hs.1
  · intro s hs
    have key : ∃ p' : ℝ, HasDerivAt
        (ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv' c.D sv Cext) p'
        s ∧ |p'| ≤ 50 := by
      rcases lt_or_ge s sv with hlt | hge
      · obtain ⟨h1, h2, h3⟩ := dressed_pre_slope (T'.psi0 (k + 1)) σv' c.D sv hZ Cext s hlt
        exact ⟨_, h1, by rw [abs_of_nonneg h2]; linarith⟩
      · have hsvS : sv ≤ S := hge.trans hs.2
        have hσ : σv' = σv := by simp only [hσv']; exact ite_eq_right (not_lt.2 hsvS)
        obtain ⟨hsv1, -, -, -, hσ0, hσ1, -, hpost, -⟩ := hXc hsvS
        have hsI : s ∈ Icc sv S := ⟨hge, hs.2⟩
        have hCd' := hCext_d s hsI
        obtain ⟨hgpos, hgabs⟩ := hgb s hsI
        have hflo : T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ Cext s := by
          rw [hCext_le s hs.2]; exact (hpost s hsI).1
        have hcap7 : Cext s ≤ 7 := by
          rw [hCext_le s hs.2]; exact (show (T'.zOf k s).C ≤
              32 / 5 from (hpost s hsI).2.2).trans (by norm_num)
        rw [hσ]
        rcases eq_or_lt_of_le hge with heq | hlt
        · subst heq
          exact ⟨0, dressed_slope_at_cross (T'.psi0 (k + 1)) σv c.D sv hψ₀ hψ1 hD'.1 hsv1 Cext
              (g sv) hCd' hflo,
            by norm_num⟩
        · by_cases hsD : s = sv + c.D
          · rw [hsD] at hCd' hgabs hflo ⊢
            obtain ⟨p', h1, h2⟩ := dressed_slope_at_land (T'.psi0 (k + 1)) σv c.D sv hψ₀ hψ1 hD Cext
                (g (sv + c.D)) 2.76
              hCd' hgabs hflo
            exact ⟨p', h1, h2.trans (by norm_num)⟩
          · obtain ⟨p', h1, h2⟩ := dressed_post_slope (T'.psi0 (k + 1)) σv c.D sv hψ₀ hψ1
                ⟨hσ0, by linarith⟩ hD' hZ
              Cext s (g s) 2.76 hlt hsD hCd' hgabs hflo hcap7
            exact ⟨p', h1, h2.trans (by norm_num)⟩
    obtain ⟨p', hF, hp'⟩ := key
    have hpeD : HasDerivAt pe (T'.psi0 (k + 1) * p') s := hF.const_mul (T'.psi0 (k + 1))
    refine ⟨hpeD.differentiableAt, ?_⟩
    rw [hpeD.deriv, abs_mul, abs_of_pos hψ₀, mul_comm]
    exact mul_le_mul_of_nonneg_right hp' hψ₀.le
  · intro u hu
    have hs := hsu u hu
    have hΦ := hΦle _ hs
    rw [hzΦ, hsof, hΩms, sub_zero, div_le_iff₀ hsq] at hΦ
    nlinarith [hΦ, hsq]

/-- Every crossing of a partial run happens at slow time at least `1`. -/
private theorem chain_drive_man_dressed_aux_svc {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (ht0 : 0 ≤ T.t k)
    (hrecP : ∀ s ∈ Icc (T'.manStart (k + 1)) t₁, StagePDE Cg T' k s)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1))) (hU4 : T'.slow k t₁ ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k t₁)) :
    ∀ sv : ℝ, 0 < sv →
    (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv := by
  intro sv hsv0 hbef hcr hsvt
  set ψ₀ := T'.psi0 (k + 1)
  set ms := T'.manStart (k + 1) with hms_def
  have hSR := hS.1
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold TowerData.slow TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
        mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_smono : ∀ s s', s < s' → T'.ofSlow k s < T'.ofSlow k s' := by
    intro s s' h; unfold TowerData.ofSlow; have := div_lt_div_of_pos_right h hϖ; linarith
  have hslow_mono : ∀ u v, u ≤ v → T'.slow k u ≤ T'.slow k v := by
    intro u v h; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have htkms : T.t k < ms := hrun.2.2.2.2.1
  have hsv_le : sv ≤ T'.slow k t₁ := by rw [← hso sv]; exact hslow_mono _ _ hsvt
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ by
    simp [TowerData.zOf, St.C]
  have henv : ∀ s ∈ Ioo 0 sv, ψ₀ * TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.zOf k s).C ∧
      (T'.zOf k s).C ≤ ψ₀ * TowerData.entryXOf (k + 1) + 1.0015 * s ^ 2 / 2 + 0.01 * s := by
    intro s hs
    set U' := T'.ofSlow k s
    have hU'lt : U' < T'.ofSlow k sv := hofSlow_smono s sv hs.2
    have hU'ms : ms ≤ U' := hofSlow_ge s hs.1.le
    have hU't : U' ≤ t₁ := hU'lt.le.trans hsvt
    have hU'I : U' ∈ Icc (T.t k) t₁ := ⟨htkms.le.trans hU'ms, hU't⟩
    have hdiff : DifferentiableAt ℝ T'.ψ U' := by
      obtain ⟨-, hd1', -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
      rcases eq_or_lt_of_le hU't with h1 | h1
      · rw [h1]; exact hd1'
      · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
        exact (hc.differentiableOn (by norm_num) U' ⟨ht0.trans hU'I.1, h1.le⟩).differentiableAt
          (Icc_mem_nhds (lt_of_le_of_lt ht0 (htkms.trans_le hU'ms)) h1)
    have hrunU : IsPartialRun T T' k c βnext U' :=
      Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U' hrun
        hSR.t_mono.monotoneOn hU'I hdiff
    obtain ⟨⟨Rk, _, -, Kk, hHk, -⟩, -⟩ := (hrecP U' ⟨hU'ms, hU't⟩) k hk le_rfl
    have hsU' : T'.slow k U' = s := hso s
    have hsvcU : ∀ sv' : ℝ, 0 < sv' →
        (∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s)
          (T'.childC k (T'.ofSlow k s)) < 1) →
        overTilt (T'.psi0 (k + 1)) (flatControl sv') (T'.childC k (T'.ofSlow k sv')) = 1 →
        T'.ofSlow k sv' ≤ U' → 1 ≤ sv' := by
      grind
    have hsolU : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
        (T'.zOf k) 0 (T'.slow k U') := by
      rw [hsU']
      have hsle : s ≤ T'.slow k t₁ := hs.2.le.trans hsv_le
      exact ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsle), fun x hx ↦
          hsol.2 x ⟨hx.1, lt_of_lt_of_le hx.2 hsle⟩⟩
    obtain ⟨sv', _, hX', -, -, henv'⟩ :=
      chain_drive_man_dressed_aux_prefixEnv T T' k hk c βnext U' hrunU Cg hS
      hHk.wf hϖ hψ₀ hψ1 hΘ₀ hsvcU U' ⟨hU'ms, le_rfl⟩ (by rw [hsU']; exact hs.1)
        (by rw [hsU']; linarith [hs.2, hsv_le])
      d hd1 hbig hsmall hsolU
    rw [hsU'] at hX' henv'
    have hs_le : s ≤ sv' := by grind
    obtain ⟨-, -, h3, h4⟩ := henv' s ⟨hs.1.le, le_min le_rfl hs_le⟩
    exact ⟨h3, h4⟩
  by_contra hlt
  push Not at hlt
  have hX01 : 0 ≤ ψ₀ * TowerData.entryXOf (k + 1) ∧ ψ₀ * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  set env : ℝ → ℝ := fun s ↦ ψ₀ * TowerData.entryXOf (k + 1) + 1.0015 * s ^ 2 / 2 +
      0.01 * s with henv_def
  set f : ℝ → ℝ := fun s ↦ (T'.zOf k s).C - env s + 1
  have hCc : ContinuousOn (fun s ↦ (T'.zOf k s).C) (Icc 0 sv) := by
    have := (continuous_apply 0).comp_continuousOn (hsol.1.mono (Icc_subset_Icc le_rfl hsv_le))
    exact this
  have henvc : Continuous env := by fun_prop
  have hfc : ContinuousOn f (Icc 0 sv) := (hCc.sub henvc.continuousOn).add continuousOn_const
  have hfb : ∀ x ∈ Ioo 0 sv, |f x| ≤ 1 := by
    intro x hx
    obtain ⟨h3, h4⟩ := henv x hx
    have hx1 : x ≤ 1 := hx.2.le.trans hlt.le
    rw [abs_le]
    constructor
    · change -1 ≤ (T'.zOf k x).C - env x + 1
      have : env x - (T'.zOf k x).C ≤ 1.0015 * x ^ 2 / 2 + 0.02 * x := by rw [henv_def]; linarith
      nlinarith [hx.1]
    · change (T'.zOf k x).C - env x + 1 ≤ 1
      rw [henv_def]; linarith
  have hfsv := chain_drive_classfacts_aux_closure f 0 sv 1 hsv0 hfc hfb sv ⟨hsv0.le, le_rfl⟩
  have hCsv : T'.childC k (T'.ofSlow k sv) ≤ 3 / 5 := by
    have h1 : (T'.zOf k sv).C - env sv + 1 ≤ 1 := (abs_le.1 hfsv).2
    have h2 : env sv ≤ 1 / 100 + 1.0015 * 1 / 2 + 0.01 * 1 := by
      change ψ₀ * TowerData.entryXOf (k + 1) + 1.0015 * sv ^ 2 / 2 + 0.01 * sv ≤ _
      nlinarith [hX01.2, hsv0, hlt]
    rw [← hzC]; linarith
  have hcross := hcr
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψpi : ψ₀ < Real.pi / 2 := by linarith only [hψ1, Real.pi_gt_three]
  have htanψ : Real.tan ψ₀ ≤ 4 / 3 * ψ₀ := by
    have h := stepFacts_suppliers_aux_tan _ hψ₀ hψ1
    have htpos : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψpi
    rw [le_div_iff₀ htpos] at h; linarith only [h]
  have htan_le : Real.tan (ψ₀ * flatControl sv) ≤ Real.tan ψ₀ := by
    unfold flatControl
    have h0 : 0 ≤ ψ₀ * flatStep sv := mul_nonneg hψ₀.le hp.1
    have h1 : ψ₀ * flatStep sv ≤ ψ₀ := by nlinarith only [hp.2, hψ₀]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith only [Real.pi_pos, h0], by linarith only [h1, hψpi]⟩
        ⟨by linarith only [Real.pi_pos, hψ₀], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (ψ₀ * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψ₀.le hp.1)
    nlinarith only [hp.1, hp.2, hψpi.le, hψ₀]
  have hval : T'.childC k (T'.ofSlow k sv) * Real.tan (ψ₀ * flatControl sv) / ψ₀ ≤ 4 / 5 := by
    rw [div_le_iff₀ hψ₀]
    rcases le_or_gt 0 (T'.childC k (T'.ofSlow k sv)) with _ | hC0
    · calc T'.childC k (T'.ofSlow k sv) * Real.tan (ψ₀ * flatControl sv)
          ≤ 3 / 5 * Real.tan ψ₀ := mul_le_mul hCsv htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * ψ₀ := by nlinarith only [htanψ, hψ₀]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0, hψ₀]
  linarith only [hval, hcross]

/-- During the manoeuvre the stage follows the dressed reduced equation with its dressing in the
box, the child tilt stays between its floor and cap, the parent's vorticity is at most
`2.8 sqrt (κ A_k)`, and `Φ ≥ 1` after the crossing. -/
theorem chain_drive_man_dressed {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s) (hms : T'.manStart (k + 1) ≤ ts)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.t k) U, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u)
    (hd : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
        (T'.zOf k) 0 (T'.slow k U)) :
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
        1 ≤ (T'.zOf k (T'.slow k u)).Φ) := by
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hd
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κ := hD.kpos
  have hS : T.State Cg k := hD.state
  have hSR := hS.1
  obtain ⟨htks, htst⟩ := hts
  obtain ⟨hmsU, hUts⟩ := hU
  set ms := T'.manStart (k + 1)
  obtain ⟨-, -, _, ht0D, -, -, -, -, -, hlay, -, -, -, hψ0, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      ⟨htks, htst⟩ hrec
  obtain ⟨hW, -, -, hWms⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts ⟨htks, htst⟩
    hrec hwf
  obtain ⟨hΘ₀, -, -, hψ1, hAms, hwbox⟩ := hWms hms
  have ht0 : 0 ≤ T.t k := by
    have := hSR.t_mono.monotoneOn (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (Nat.zero_le k)
    rw [hSR.t_zero] at this; exact this
  obtain ⟨-, -, hAlo, -, hAkpos⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts ⟨htks, htst⟩
    hrec ms ⟨ht0D.le, le_min hms le_rfl⟩
  have hAms_pos : 0 < T'.Agrad k ms := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAkpos) hAlo
  have hκA : 0 < κ * T'.Agrad k ms := mul_pos hκ hAms_pos
  have hϖ : 0 < T'.varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 hκA)
  have hΩms : T'.Omega k ms = 0 := (hW ms ⟨ht0D.le, le_min hms le_rfl⟩).2.1
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold TowerData.slow TowerData.varpiS; ring
  have hslow_mono : ∀ u v, u ≤ v → T'.slow k u ≤ T'.slow k v := by
    intro u v h; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hAfk : T'.Aflat k = T.Aflat k := (hlay k le_rfl).2.1
  have hσk_pos : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have hσm_le : Real.sqrt (κ * T'.Agrad k ms) ≤ Real.exp 0.0032 * T'.sigmaFlat k := by
    have h1 : κ * T'.Agrad k ms ≤ Real.exp 0.0064 * (κ * T'.Aflat k) := by
      rw [hAfk]; nlinarith [hAms]
    calc Real.sqrt (κ * T'.Agrad k ms) ≤
          Real.sqrt (Real.exp 0.0064 * (κ * T'.Aflat k)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp 0.0064) * T'.sigmaFlat k := by
        rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
      _ = Real.exp 0.0032 * T'.sigmaFlat k := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have he : Real.exp 0.0032 ≤ 1.0033 := by cega
  have hslow_ts : T'.slow k ts ≤ 4 := by
    rw [hslow_eq]; unfold TowerData.varpiS
    have hel := helapsed hms
    have hdt : 0 ≤ ts - ms := by linarith
    have h1 := mul_le_mul_of_nonneg_left hσm_le (mul_nonneg hψ0.le hdt)
    have : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k ms) * (ts - ms) =
        T'.psi0 (k + 1) * (ts - ms) * Real.sqrt (κ * T'.Agrad k ms) := by ring
    rw [this]
    nlinarith [Real.exp_pos (0.0032 : ℝ), hψ0, hσk_pos]
  have hU4 : T'.slow k U ≤ 4 := (hslow_mono U ts hUts).trans hslow_ts
  have hUt1 : U ≤ t₁ := hUts.trans htst
  have hUI : U ∈ Icc (T.t k) t₁ := ⟨ht0D.le.trans hmsU, hUt1⟩
  have hdiffU : DifferentiableAt ℝ T'.ψ U := by
    obtain ⟨-, hd1', -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le hUt1 with h1 | h1
    · rw [h1]; exact hd1'
    · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (hc.differentiableOn (by norm_num) U ⟨ht0.trans hUI.1, h1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_le_of_lt ht0 (ht0D.trans_le hmsU)) h1)
  have hrunU : IsPartialRun T T' k c βnext U :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ U hrun hSR.t_mono.monotoneOn hUI hdiffU
  have hrecP : ∀ s ∈ Icc ms U, StagePDE Cg T' k s :=
    fun s hs ↦ (hrec s ⟨ht0D.le.trans hs.1, hs.2.trans hUts⟩).2.1
  obtain ⟨⟨Rk, _, -, Kk, hHk, -⟩, -⟩ := (hrecP U ⟨hmsU, le_rfl⟩) k hk le_rfl
  have hwfU : (T'.bg k U).WellFormed := hHk.wf
  have hsvc := chain_drive_man_dressed_aux_svc T T' k hk c βnext U hrunU Cg hS ht0 hrecP hϖ
      hψ0 hψ1 hΘ₀ hU4 d
    hd1 hbig hsmall hsol
  have hbox : IsBoxPoint (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1)) (T'.growth (k + 1) ms)
      (T'.levelScale k * T'.whatD (k + 1) ms / T'.growth (k + 1) ms) := by
    refine ⟨⟨hψ0, hψ1, ?_, hwbox⟩, hΘ₀⟩
    unfold TowerData.entryXOf; split_ifs <;> simp
  have hovU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k U ≤ sv + c.D + 1 / 20 :=
    fun sv h ↦ (hslow_mono U ts hUts).trans (hov sv h)
  obtain ⟨hfloorΦ, hcap, hlow⟩ :=
    chain_drive_man_dressed_aux_floorCap T T' k hk c βnext U hrunU Cg hS hwfU hϖ hψ0 hψ1
    hΘ₀ hsvc U ⟨hmsU, le_rfl⟩ hU4 d hd1 hbig hsmall hsol hD.lw hbox hcapU hovU
  have h21 : (∀ s' ∈ Icc 0 (T'.slow k U),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
      T'.slow k U ≤ 2.1 :=
    fun hunc ↦ chain_drive_man_dressed_aux_cross21 T T' k hk c βnext U hrunU Cg hS hwfU hϖ
      hψ0 hψ1 hΘ₀ hsvc U
      ⟨hmsU, le_rfl⟩ d hd1 hbig hsmall hsol hunc
  have hcoast := chain_drive_man_dressed_aux_coast T T' k hk c βnext U hrunU Cg hS hwfU hϖ
      hψ0 hψ1 hΘ₀ hsvc U
    ⟨hmsU, le_rfl⟩ hU4 d hd1 hbig hsmall hsol
  have hlev := chain_drive_man_dressed_aux_level NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts ⟨htks, htst⟩
    helapsed hrec hwf hcross hms U ⟨hmsU, hUts⟩ hcapU hlevU hkhatU
  have hA := chain_drive_man_dressed_aux_Aratio NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts ⟨htks, htst⟩
    helapsed hrec hms U ⟨hmsU, hUts⟩ hcapU hlevU hkhatU
  have hbundle := chain_drive_man_dressed_aux_bundle T T' k hk c βnext t₁ hrun Cg hS hϖ hψ0 hψ1 hΘ₀
      U ⟨hmsU, hUt1⟩ hU4 hwfU hsvc d hd1
    hbig hsmall hsol hD.lw hbox hcap h21 hΩms hκA hfloorΦ
  exact ⟨fun u hu ↦ (hcap u hu).trans (by norm_num), hlev, h21, fun u hu hx ↦ (hfloorΦ u hu hx).1,
      hcoast, hlow, hA,
    hbundle, fun u hu hx ↦ (hfloorΦ u hu hx).2⟩

end Tower
end BoussinesqBlowup
