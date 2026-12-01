/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1
import Mathlib.Analysis.Calculus.Deriv.Prod

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.FamilyDict
public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.HitsGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.BootBReadback

/-!
# Step G from the growth run

The workhorse of Step G of Lemma S. For a datum in standing, the stage conclusions give the virtual
growth trajectory of stage `j + 1`: it solves the growth field, starts at the planted state and
stays in the recovered growth boxes. Every member of the kick family agrees with it as long as the
bootstrap boxes and the growth control hold (`family_eqOn_virtualGrowth_of_control`, `member_at`).
The growth boxes then read back as the printed clauses of Step G on the family readout.

The results are the coefficient windows and positivity (`coeff_box_of_standing`,
`coeff_printed_of_standing`), the covector length and `e^ρ` windows, the slope ratio
(`slopeRatio_printed_of_standing`), the rates of `a` and `b` (`rates_printed_of_standing`), the
signs of the top pair, the top-pair part (`growthTopPair_of_standing`) and the relative tilt window.
The drift part is `GrowthGoalDrift.growthDrift_of_standing`, which uses
`family_eqOn_virtualGrowth_of_control` and `box_recovered`. The identities `GamTopG_eq_rec`,
`LTopG_eq_rec`, `frakS_eq_frakSG`, `aLoG_eq`, `aHiG_eq`, `bLoG_eq` and `bHiG_eq` match the growth
caps of `RecoverGTop` with readout quantities.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace AffineCore.Construction.StageAnalysis.GrowthRun

open AffineCore AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Skeleton
open AffineCore.Skeleton.StageAux
open Protocol

/-- The stage setup of the datum's stage. -/
abbrev su (d : LeafData) : Protocol.StageSetup d.j := Readout.stageSetup d.pd d.j

/-- In standing, the inputs of the datum's stage are regular. -/
theorem regularInputs_top (d : LeafData) (hst : GenStanding d) :
    (su d).RegularInputs d.pd.pr d.pd.th := by
  have hj := hst.one_le
  obtain ⟨_, _⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hsch := hst.sched
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hsch.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h; exact h
  have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hsch.Lam_pos
    rw [ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k] at h; exact h
  have hbl : 0 ≤ (Readout.inputs d.pd d.j).blendLen / (Readout.inputs d.pd d.j).Gam := by
    have e : (Readout.inputs d.pd d.j).blendLen = 1 :=
      ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
    rw [e]; exact div_nonneg zero_le_one hΓ.le
  exact ReadoutAlong.regularInputs_protocolData d.W hst.hP d.N1 d.k d.j
    (fun j hj ↦ (zero_lt_one.trans_le
      (Skeleton.StageAux.ScheduleItemsS1.schedB1_N_ge d.P d.N1 hst.hN1.le j hj).1).ne')
        hΓ.le hΛ.le hbl

/-- The landing time of stage `n + 1` in any family readout is the stage setup's `t_b`, by
definition. -/
private theorem rec_tB_succ_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (familyReadout W P N1 k m l).tB (n + 1) =
      (Readout.stageSetup (protocolData W.CS P N1 k) n).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by rfl

/-- The scale `σ_{n+1}` of any family readout is the readout scale of stage `n`. -/
private theorem rec_sigma_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (familyReadout W P N1 k m l).sigma (n + 1) = Readout.sigma (protocolData W.CS P N1 k) n := by
  rfl

/-- On the window of stage `J`, the relative tilt `ϑ_{i+1}` of the family readout is the relative
tilt `relTilt` of the stage state of the member. -/
theorem rec_vartheta_eq_relTilt (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (l : ℝ) {J : ℕ} {t : ℝ}
    (hw : Readout.tIn (protocolData W.CS P N1 k) J ≤ t ∧
      t ≤ Readout.tB (protocolData W.CS P N1 k) J)
    (i : Fin (J + 1)) :
    (familyReadout W P N1 k (J + 1) l).vartheta (i.val + 1) t =
      BoxesGrowth.relTilt (Readout.stageSetup (protocolData W.CS P N1 k) J).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) J).family
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th l t) i :=
  BootBReadback.familyReadout_vartheta_eq_relTilt W P N1 k l hw i

/-- Under the bootstrap boxes up to `t'`, every covector below the newest points upward on
`[t_in, t']`. -/
private theorem zeta2_pos_of_bootB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t' : ℝ} (hB : BootB W P ε N1 k S m t')
    {t : ℝ} (ht : t ∈ Icc (S.tIn m) t') {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m - 1) :
    0 < (S.zeta i t) 1 := by
  obtain ⟨-, hmid, -⟩ := hB.2 t ht
  exact lt_trans (by norm_num) (hmid i h1 h2).2.2

/-- The virtual growth solves the growth field on `[t_in, c]` for every `c` up to the horizon. -/
theorem growth_solvesOn (d : LeafData)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {c : ℝ} (hc : c ∈ Icc (su d).tin (su d).thor) :
    ODE.SolvesOn (StageField.growthField d.pd.pr (su d).P) ((su d).U d.pd.th) (su d).tin c
      ((su d).virtualGrowth d.pd.pr d.pd.th) :=
  hC.growth_solves.mono le_rfl hc.2

/-- The virtual growth starts at the planted state. -/
theorem growth_tin (d : LeafData) :
    (su d).virtualGrowth d.pd.pr d.pd.th (su d).tin = (su d).x0 := ODE.flow_self

/-- The virtual growth stays in the recovered growth boxes up to the horizon. -/
theorem growth_inRecovered (d : LeafData)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j)) :
    ∀ t ∈ Icc (su d).tin (su d).thor,
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((su d).virtualGrowth d.pd.pr d.pd.th t) :=
  fun t ht ↦ (StageSetup.Boxes.toRunData_recovered _ _).1 (hC.growth_recovered t ht)

/-- The virtual growth stays in the assumed growth boxes up to the horizon. -/
theorem growth_inAssumed (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j)) :
    ∀ t ∈ Icc (su d).tin (su d).thor,
      ((recordOf d).gBoxes d.pd d.j).InAssumed ((su d).virtualGrowth d.pd.pr d.pd.th t) :=
  fun t ht ↦ RecoverGTop.gAssumed_of_gRecovered d hst (growth_inRecovered d hC t ht)

/-- The planting time of the family readout is the stage setup's `t_in`. -/
theorem famR_tIn (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) = (su d).tin := by rfl

/-- The landing time of the family readout is the stage setup's `t_b`. -/
private theorem famR_tB (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1) = (su d).tb d.pd.pr d.pd.th :=
  rec_tB_succ_eq d.W d.P d.N1 d.k (d.j + 1) lam d.j

/-- Under the bootstrap boxes and the growth control up to `t' ≤ t_b`, the member with kick `λ`
agrees with the virtual growth on `[t_in, t']`. -/
theorem family_eqOn_virtualGrowth_of_control (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (ht' : Readout.tIn d.pd d.j ≤ t' ∧ t' ≤ Readout.tB d.pd d.j)
    (hboot : BootB d.W d.P d.eps d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc (Readout.tIn d.pd d.j) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t) :
    EqOn ((su d).family d.pd.pr d.pd.th lam) ((su d).virtualGrowth d.pd.pr d.pd.th)
      (Icc (su d).tin t') := by
  have hj := hst.one_le
  obtain ⟨j, hjd⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
  have H := regularInputs_top d hst
  have htimes := Bridge.stage_times_eq d.pd d.j
  have htin : Readout.tIn d.pd d.j = (su d).tin := htimes.1
  have htb : Readout.tB d.pd d.j = (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1
  have hfam : ODE.SolvesOn ((su d).fieldAt d.pd.pr d.pd.th lam) ((su d).U d.pd.th) (su d).tin t'
      ((su d).family d.pd.pr d.pd.th lam) :=
    (hC.family_solves lam hl).mono le_rfl (htb ▸ ht'.2)
  have hgrow : ODE.SolvesOn (StageField.growthField d.pd.pr (su d).P)
      ((su d).U d.pd.th) (su d).tin t'
      ((su d).family d.pd.pr d.pd.th lam) := by
    refine hfam.congr_field fun t ht ↦ ?_
    have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
      ⟨htin ▸ ht.1.le, ht.2.le.trans ht'.2⟩
    have hsign : ∀ i : Fin (d.j + 1), i < (⟨d.j - 1, by omega⟩ : Fin (d.j + 1)) →
        0 < (Readings.zeta (Readout.stageOut d.pd d.j).P
          ((su d).family d.pd.pr d.pd.th lam t) i) 1 := by
      intro i hi
      have hfloor := zeta2_pos_of_bootB hboot (i := i.val + 1)
        ⟨by rw [ReadoutAlong.familyReadout_tIn_succ]; exact hw.1, ht.2.le⟩ (by omega) (by omega)
      rw [Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k lam hw i] at hfloor
      exact hfloor
    have hfb := (FamilyDict.fam_feedback_succ d.W d.P d.N1 d.k lam hw ⟨d.j - 1, by omega⟩ hsign).2
    have hidx : (⟨d.j - 1, by omega⟩ : Fin (d.j + 1)).val + 1 = d.j := by simp; omega
    rw [hidx] at hfb
    have hu : StageField.control d.pd.pr (su d).P (su d).clock
        ((su d).frozenAt d.pd.pr d.pd.th lam) t
        ((su d).family d.pd.pr d.pd.th lam t) =
        StageField.growthControl d.pd.pr (su d).P t ((su d).family d.pd.pr d.pd.th lam t) := by
      have h1 : StageField.control d.pd.pr (su d).P (su d).clock
          ((su d).frozenAt d.pd.pr d.pd.th lam) t ((su d).family d.pd.pr d.pd.th lam t) =
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t := by
        rw [Bridge.familyReadout_psidot_eq d.W d.P d.N1 d.k lam hw]; rfl
      rw [h1, hctrl t ⟨hw.1, ht.2.le⟩, hfb]
      change _ = Readings.feedback d.pd.pr.eta (su d).P t _ (d.j + 1 - 1)
      rw [Nat.add_sub_cancel]; rfl
    change StageField.fieldWith d.pd.pr.eta (su d).P _ t _ =
        StageField.fieldWith d.pd.pr.eta (su d).P _ t _
    unfold StageField.fieldWith
    rw [hu]
  have hvg : ODE.SolvesOn (StageField.growthField d.pd.pr (su d).P) ((su d).U d.pd.th) (su d).tin t'
      ((su d).virtualGrowth d.pd.pr d.pd.th) :=
    hC.growth_solves.mono le_rfl ((htb ▸ ht'.2).trans hC.tb_le_thor)
  exact RunGlue.uniqueSolutions_growthField H (su d).tin t' t' le_rfl _ _ hgrow hvg
    (by rw [growth_tin]; exact ODE.flow_self)

/-- The kick range of the protocol readout at stage `j + 1` is that of the stage setup. -/
theorem lamDom_eq (d : LeafData) :
    (Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1) = (su d).inp.lamMax := by
  rw [ReadoutDict.readout_lamMax_succ]; rfl

/-- The bootstrap boxes `BootBJ` up to `t'` put `t'` in the stage window `[t_in, t_b]`. -/
theorem window_of_bootB_J (d : LeafData) {lam t' : ℝ}
    (h : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t') :
    Readout.tIn d.pd d.j ≤ t' ∧ t' ≤ Readout.tB d.pd d.j := by
  obtain ⟨h1, h2, -⟩ := h
  rw [famR_tIn] at h1
  rw [famR_tB] at h2
  exact ⟨(Bridge.stage_times_eq d.pd d.j).1 ▸ h1, (Bridge.stage_times_eq d.pd d.j).2.2.2.1 ▸ h2⟩

/-- Each growth box holds in its recovered band along the virtual growth. -/
theorem box_recovered (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {t : ℝ} (ht : t ∈ Icc (su d).tin (su d).thor) {b : StageSetup.Boxes.BoxSpec d.j}
    (hb : b ∈ BoxesGrowth.growthList d.cG d.pd d.j) :
    b.lo' ≤ b.f ((su d).virtualGrowth d.pd.pr d.pd.th t) ∧
      b.f ((su d).virtualGrowth d.pd.pr d.pd.th t) ≤ b.hi' :=
  RecoverGTop.recovered_of_mem d hst.one_le (growth_inRecovered d hC t ht) hb

/-- Under the bootstrap boxes up to `t'`, the covectors below the newest have positive vertical
component on `[t_in, t']`. -/
theorem charts_of_bootB (d : LeafData) {lam t' t : ℝ}
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (ht : Readout.tIn d.pd d.j ≤ t ∧ t ≤ t') :
    ∀ i : Fin (d.j + 1), i.val + 1 < (Fin.last d.j).val + 1 →
      0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (i.val + 1) t 1 := by
  intro i hi
  rw [Fin.val_last] at hi
  exact zeta2_pos_of_bootB hB (i := i.val + 1)
    ⟨by rw [ReadoutAlong.familyReadout_tIn_succ]; exact ht.1, ht.2⟩ (by omega) (by omega)

/-- The growth windows `GrowthWindows` hold along the virtual growth up to `c`. -/
theorem growth_windows (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {c : ℝ} (hc : c ∈ Icc (su d).tin (su d).thor) :
    RecoverGTop.GrowthWindows d c ((su d).virtualGrowth d.pd.pr d.pd.th) :=
  RecoverGTop.growthWindows_of_values d hst (RecoverGTop.growthValues_ofLetters d hst.hcGeq)
    (growth_solvesOn d hC hc) (growth_tin d) (fun t ht ↦
      growth_inRecovered d hC t ⟨ht.1, ht.2.trans hc.2⟩)

/-- At a time `t` of a member's window under the bootstrap and the growth control: `t` lies in the
stage window and before the horizon and `t_b`, and the member equals the virtual growth at `t`. -/
theorem member_at (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    (Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j) ∧ t ∈ Icc (su d).tin (su d).thor ∧
      t ≤ (su d).tb d.pd.pr d.pd.th ∧ t' ≤ (su d).tb d.pd.pr d.pd.th ∧
      (su d).family d.pd.pr d.pd.th lam t = (su d).virtualGrowth d.pd.pr d.pd.th t := by
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by
    intro s hs; exact hctrl s (by rw [famR_tIn, ← htimes.1]; exact hs)
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have htI : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j := by
    rw [famR_tIn, ← htimes.1] at ht; exact ⟨ht.1, ht.2.trans ht'.2⟩
  have httin : (su d).tin ≤ t := htimes.1 ▸ htI.1
  have httb : t ≤ (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1 ▸ htI.2
  have ht'b : t' ≤ (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1 ▸ ht'.2
  exact ⟨htI, ⟨httin, httb.trans hC.tb_le_thor⟩, httb, ht'b,
    heq ⟨httin, by rw [famR_tIn] at ht; exact ht.2⟩⟩

/-- For a member under the bootstrap and the growth control, `a` and `b` of the newest layer are
positive on `[t_in, t']`. -/
theorem coeff_pos_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t ∧
      0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have hW := growth_windows d hst hC hthor
  have ha := hW.acoef_lo t ⟨hthor.1, le_rfl⟩
  have hb := hW.bcoef_pos t ⟨hthor.1, le_rfl⟩
  have hapos := lt_of_lt_of_le (RecoverGTop.aLoG_pos d hst hst.hCdef) ha
  have ea := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    (charts_of_bootB d hB ⟨htI.1, ht.2⟩)
  have eb := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at ea eb
  refine ⟨?_, ?_⟩
  · rw [ea]
    change 0 < Readings.acoef d.pd.pr.eta (su d).P t
        ((su d).family d.pd.pr d.pd.th lam t) (Fin.last d.j)
    rw [hxt]; exact hapos
  · rw [eb]
    change 0 < Readings.bcoef (su d).P ((su d).family d.pd.pr d.pd.th lam t) (Fin.last d.j)
    rw [hxt]; exact hb

/-- For a member under the bootstrap and the growth control, `a`, `b` and `sqrt (b / a)` stay in the
growth cap windows `[aLoG, aHiG]`, `[bLoG, bHiG]` and `[usLoG, usHiG]`. -/
private theorem coeff_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    (RecoverGTop.aLoG d ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1
      d.k (d.j + 1) t ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t ≤
        RecoverGTop.aHiG d) ∧
    (0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t ∧
      RecoverGTop.bLoG d ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P
        d.N1 (d.j + 1) t ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t ≤
        RecoverGTop.bHiG d) ∧
    (RecoverGTop.usLoG d ≤
        Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t /
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t) ∧
      Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t /
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t) ≤
        RecoverGTop.usHiG d) := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have hW := growth_windows d hst hC hthor
  have htt : t ∈ Icc (su d).tin t := ⟨hthor.1, le_rfl⟩
  have ea := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    (charts_of_bootB d hB ⟨htI.1, ht.2⟩)
  have eb := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at ea eb
  have ea' : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t =
      Readings.acoef d.pd.pr.eta (su d).P t ((su d).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) := by
    rw [ea, ← hxt]; rfl
  have eb' : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t =
      Readings.bcoef (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := by
    rw [eb, ← hxt]; rfl
  rw [ea', eb']
  exact ⟨⟨hW.acoef_lo t htt, hW.acoef_hi t htt⟩,
      ⟨hW.bcoef_pos t htt, hW.bcoef_lo t htt, hW.bcoef_hi t htt⟩,
    ⟨hW.ustar_lo t htt, hW.ustar_hi t htt⟩⟩

/-- For a member under the bootstrap and the growth control, the newest covector length stays in
`[1 - k_GD εs, 1 + 2 k_GD εs]`. -/
private theorem chi_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    1 - d.L.kGrowthDrift * d.epsS ≤
      ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖ ∧
      ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖ ≤
        1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have hbox := box_recovered d hst hC hthor (BootBReadback.specChi_mem d.cG d.pd d.j)
  have hζ := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at hζ
  have hP : (Readout.stageOut d.pd d.j).P = (su d).P := (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2
  have hζ' : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t =
      Readings.zeta (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := by
    rw [hζ, ← hxt, ← hP]; rfl
  have hlo : (BoxesGrowth.specChi d.cG d.pd d.j).lo' = d.cG.box.chiLoR := rfl
  have hhi : (BoxesGrowth.specChi d.cG d.pd d.j).hi' = d.cG.box.chiHiR := rfl
  have hf : (BoxesGrowth.specChi d.cG d.pd d.j).f ((su d).virtualGrowth d.pd.pr d.pd.th t) =
      ‖Readings.zeta (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j)‖ := rfl
  rw [hlo, hhi, hf, hv.chiLoR, hv.chiHiR] at hbox
  rw [hζ']; exact hbox

/-- For a member under the bootstrap and the growth control, `Ω` divided by the planted eigen-slope
times `min (Θ, -P(t_in) / 2)` stays in the recovered slope band `[rLoR, rHiR]`. -/
private theorem slopeRatio_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    d.cG.box.rLoR ≤
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t /
          (Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) /
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))) *
            min ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t)
              (-((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) / 2))) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t /
          (Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) /
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))) *
            min ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t)
              (-((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) / 2))) ≤
        d.cG.box.rHiR := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have ht0 : R.tIn (d.j + 1) ∈ Icc (R.tIn (d.j + 1)) t' := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨htI0, _, -, -, hxt0⟩ := member_at d hst hC hl hBJ hB hctrl ht0
  have htin : R.tIn (d.j + 1) = (su d).tin := famR_tIn d lam
  have hx00 : (su d).family d.pd.pr d.pd.th lam (R.tIn (d.j + 1)) = (su d).x0 := by
    rw [hxt0, htin, growth_tin]
  have hbox := box_recovered d hst hC hthor (RecoverGTop.specSlopeRatio_mem d.cG d.pd d.j)
  have hP : (Readout.stageOut d.pd d.j).P = (su d).P := (Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2
  have eΩ := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΘ0 := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam htI0 (Fin.last d.j)
  have ea0 := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam htI0 (Fin.last d.j)
    (charts_of_bootB d hB ⟨htI0.1, ht0.2⟩)
  have eb0 := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam htI0 (Fin.last d.j)
  rw [Fin.val_last] at eΩ eΘ eΘ0 ea0 eb0
  have eΩ' : R.Omega (d.j + 1) t =
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j) := by
    rw [hR, eΩ, ← hxt]; rfl
  have eΘ' : R.Theta (d.j + 1) t =
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j) := by
    rw [hR, eΘ, ← hxt]; rfl
  have eP0 : R.Pamp (d.j + 1) (R.tIn (d.j + 1)) = Readings.Pamp (su d).x0 (Fin.last d.j) := by
    change -(R.Theta (d.j + 1) (R.tIn (d.j + 1))) = -((su d).x0.Theta (Fin.last d.j))
    rw [hR, eΘ0, ← hx00]; rfl
  have eu0 : Real.sqrt (R.bcoef d.P d.N1 (d.j + 1) (R.tIn (d.j + 1)) /
        R.acoef d.P d.N1 d.k (d.j + 1) (R.tIn (d.j + 1))) =
      Readings.ustar d.pd.pr.eta (su d).P (su d).tin (su d).x0 (Fin.last d.j) := by
    unfold Readings.ustar
    rw [hR, ea0, eb0, ← hx00, htin]; rfl
  have hlo : (BoxesGrowth.specSlopeRatio d.cG d.pd d.j).lo' = d.cG.box.rLoR := rfl
  have hhi : (BoxesGrowth.specSlopeRatio d.cG d.pd d.j).hi' = d.cG.box.rHiR := rfl
  have hf : (BoxesGrowth.specSlopeRatio d.cG d.pd d.j).f ((su d).virtualGrowth d.pd.pr d.pd.th t) =
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j) /
        (Readings.ustar d.pd.pr.eta (su d).P (su d).tin (su d).x0 (Fin.last d.j) *
          min (((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j))
            (-(Readings.Pamp (su d).x0 (Fin.last d.j) / 2))) := rfl
  rw [hlo, hhi, hf] at hbox
  rw [eΩ', eΘ', eP0, eu0]
  exact hbox

/-- In standing, `k_GD εs ≤ 1/2`. -/
private theorem kGD_le_half (d : LeafData) (hst : GenStanding d) :
    d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
  have := hst.hsmall.blend_chi1
  nlinarith [hst.hL.kBlendDrift_pos, hst.hεs]

/-- For a member under the bootstrap and the growth control, `e^ρ` of the newest layer stays in
`[1 - k_GD εs, 1 + 2 k_GD εs]`. -/
theorem exp_rho_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    1 - d.L.kGrowthDrift * d.epsS ≤
      Real.exp ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho (d.j + 1) t) ∧
      Real.exp ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho (d.j + 1) t) ≤
        1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
  obtain ⟨h1, h2⟩ := chi_box_of_standing d hst hC hl hBJ hB hctrl ht
  have hpos : 0 < ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖ :=
    lt_of_lt_of_le (by linarith [kGD_le_half d hst]) h1
  change 1 - d.L.kGrowthDrift * d.epsS ≤
      Real.exp (Real.log ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖) ∧
    Real.exp (Real.log ‖(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (d.j + 1) t‖) ≤
      1 + 2 * (d.L.kGrowthDrift * d.epsS)
  rw [Real.exp_log hpos]
  exact ⟨h1, h2⟩

/-- For a member under the bootstrap and the growth control, at each `t ∈ (t_in, t')` the
coefficients `a` and `b` have derivatives `da`, `db` with `|da| ≤ raG · a` and `|db| ≤ rbG · b`. -/
private theorem rates_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Ioo ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    ∃ da db : ℝ,
      HasDerivAt (fun s ↦ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P
        d.N1 d.k (d.j + 1) s) da t ∧
      HasDerivAt (fun s ↦ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef
        d.P d.N1 (d.j + 1) s) db t ∧
      |da| ≤ RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) *
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t ∧
      |db| ≤ RecoverGTop.rbG d * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1
          (d.j + 1) t := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have H := regularInputs_top d hst
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  have htin : R.tIn (d.j + 1) = (su d).tin := famR_tIn d lam
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t', R.psidot s =
      R.feedback d.P d.N1 d.k d.j s := by
    grind
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have ht'b : t' ≤ (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1 ▸ ht'.2
  have hc : t' ∈ Icc (su d).tin (su d).thor :=
    ⟨htin ▸ ht.1.le.trans ht.2.le, ht'b.trans hC.tb_le_thor⟩
  have htoo : t ∈ Ioo (su d).tin t' := ⟨htin ▸ ht.1, ht.2⟩
  have hx := growth_solvesOn d hC hc
  have hx0 := growth_tin d
  have hrec : ∀ s ∈ Icc (su d).tin t',
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((su d).virtualGrowth d.pd.pr d.pd.th s) :=
    fun s hs ↦ growth_inRecovered d hC s ⟨hs.1, hs.2.trans hc.2⟩
  have hass := fun s hs ↦ RecoverGTop.gAssumed_of_gRecovered d hst (hrec s hs)
  have hF := fun s hs ↦ RecoverGTop.growthRecAt_of_recovered d hst (hrec s hs)
  have hcb := RecoverGTop.chartBudgetG_of_standing d hst
  have hRates := RecoverGOldRates.oldLayerRates_of d hst hcb ⟨hx, hx0, hass⟩ t htoo
  set fa : ℝ → ℝ := fun s ↦
      Readings.acoef d.pd.pr.eta (su d).P s ((su d).virtualGrowth d.pd.pr d.pd.th s)
    (Fin.last d.j)
  set fb : ℝ → ℝ := fun s ↦
      Readings.bcoef (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th s) (Fin.last d.j)
  have hmem := hx.mem t (Ioo_subset_Icc_self htoo)
  have hζ2 : Readings.zeta (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) 1 ≠ 0 :=
    (lt_of_le_of_lt hth.z2 ((hmem (Fin.last d.j)).2.2 (by simp))).ne'
  have hdb : HasDerivAt fb (deriv fb t) t :=
    (GrowthReadings.hasDerivAt_bcoef_top_growth hx hj htoo hζ2).differentiableAt.hasDerivAt
  have hda : HasDerivAt fa (deriv fa t) t := by
    have hsm := Regularity.contDiffOn_acoef (P := (su d).P) hth H.profiles.eta_smooth
        H.freq (Fin.last d.j)
    have hopen : IsOpen (Regularity.W (su d).P d.pd.th) := isOpen_univ.prod (StageSetup.isOpen_U H)
    have hp : (t, (su d).virtualGrowth d.pd.pr d.pd.th t) ∈ Regularity.W (su d).P d.pd.th :=
      Regularity.mem_W.2 hmem
    have hdiff := ((hsm.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun s ↦ (s, (su d).virtualGrowth d.pd.pr d.pd.th s))
        (1, StageField.growthField d.pd.pr (su d).P t ((su d).virtualGrowth d.pd.pr d.pd.th t)) t :=
      (hasDerivAt_id t).prodMk (hx.derivAt t htoo)
    exact (hdiff.comp_hasDerivAt t hcurve).differentiableAt.hasDerivAt
  have hba := RecoverGTop.acoef_rate_of d hst hv ⟨hx, hx0, hass⟩ hF htoo hRates
  have hbb := RecoverGTop.bcoef_rate_of d hst hv ⟨hx, hx0, hass⟩ hF t htoo
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (R.tIn (d.j + 1)) t' := isOpen_Ioo.mem_nhds ht
  have hwin : ∀ s ∈ Ioo (R.tIn (d.j + 1)) t', Readout.tIn d.pd d.j ≤ s ∧ s ≤ Readout.tB d.pd d.j :=
    fun s hs ↦ ⟨by rw [htimes.1, ← htin]; exact hs.1.le, hs.2.le.trans ht'.2⟩
  have hxs : ∀ s ∈ Ioo (R.tIn (d.j + 1)) t',
      (su d).family d.pd.pr d.pd.th lam s = (su d).virtualGrowth d.pd.pr d.pd.th s :=
    fun s hs ↦ heq ⟨htin ▸ hs.1.le, hs.2.le⟩
  have eqa : ∀ᶠ s in 𝓝 t, R.acoef d.P d.N1 d.k (d.j + 1) s = fa s := by
    filter_upwards [hnear] with s hs
    have e := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam (hwin s hs) (Fin.last d.j)
      (charts_of_bootB d hB ⟨(hwin s hs).1, hs.2.le⟩)
    rw [Fin.val_last] at e
    rw [hR, e]
    change _ = Readings.acoef d.pd.pr.eta (su d).P s
        ((su d).virtualGrowth d.pd.pr d.pd.th s) (Fin.last d.j)
    rw [← hxs s hs]; rfl
  have eqb : ∀ᶠ s in 𝓝 t, R.bcoef d.P d.N1 (d.j + 1) s = fb s := by
    filter_upwards [hnear] with s hs
    have e := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam (hwin s hs) (Fin.last d.j)
    rw [Fin.val_last] at e
    rw [hR, e]
    change _ = Readings.bcoef (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th s) (Fin.last d.j)
    rw [← hxs s hs]; rfl
  have eqa0 : R.acoef d.P d.N1 d.k (d.j + 1) t = fa t := eqa.self_of_nhds
  have eqb0 : R.bcoef d.P d.N1 (d.j + 1) t = fb t := eqb.self_of_nhds
  refine ⟨deriv fa t, deriv fb t, hda.congr_of_eventuallyEq eqa,
      hdb.congr_of_eventuallyEq eqb, ?_, ?_⟩
  · rw [eqa0]; exact hba
  · rw [eqb0]; exact hbb

/-- At planting, a stage `j + 1 ≥ 2` with Hypothesis (H), a negative seed and a positive eigen-slope
has negative `Θ` and `Ω` for its newest layer. -/
private theorem x0_top_neg (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (j : ℕ) (hj : 1 ≤ j) (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) j) = j)
    (hseed : (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.seed < 0)
    (hu0 : 0 < Readings.ustar (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) j).P
      (Readout.tIn (protocolData W.CS P N1 k) j)
        (Readout.stageSetup (protocolData W.CS P N1 k) j).x0 (Fin.last j)) :
    (Readout.stageSetup (protocolData W.CS P N1 k) j).x0.Theta (Fin.last j) < 0 ∧
      (Readout.stageSetup (protocolData W.CS P N1 k) j).x0.Omega (Fin.last j) < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  rw [hPF.top_Theta, hPF.top_Omega]
  exact ⟨hseed, mul_neg_of_pos_of_neg hu0 hseed⟩

/-- In standing, the planted state has negative `Θ` and `Ω` for the newest layer. -/
theorem top_planting_neg (d : LeafData) (hst : GenStanding d) :
    ((su d).virtualGrowth d.pd.pr d.pd.th (su d).tin).Theta (Fin.last d.j) < 0 ∧
      ((su d).virtualGrowth d.pd.pr d.pd.th (su d).tin).Omega (Fin.last d.j) < 0 := by
  rw [Protocol.StageSetup.StageLeaves.virtualGrowth_self]
  have hu0 := hst.growthFacts.ustar0_pos
  have htin := (Bridge.stage_times_eq d.pd d.j).1
  exact x0_top_neg d.W d.P d.N1 d.k d.C d.j hst.one_le hst.hH (RecoverGParent.idx_at_tIn d hst)
    hst.growthFacts.seed_neg
    (by rw [show Readout.tIn (protocolData d.W.CS d.P d.N1 d.k) d.j =
         (su d).tin from htin]; exact hu0)

/-- Along the virtual growth the newest layer keeps `Θ < 0` and `Ω < 0`. -/
theorem top_neg_along_growth (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {c : ℝ} (hc : c ∈ Icc (su d).tin (su d).thor) :
    ∀ t ∈ Icc (su d).tin c, ((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j) < 0 ∧
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j) < 0 := by
  have hW := growth_windows d hst hC hc
  have hac : ∀ t ∈ Ioo (su d).tin c,
      0 < Readings.acoef d.pd.pr.eta (su d).P t ((su d).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j) :=
    fun t ht ↦ lt_of_lt_of_le (RecoverGTop.aLoG_pos d hst hst.hCdef)
      (hW.acoef_lo t (Ioo_subset_Icc_self ht))
  have hbc : ∀ t ∈ Ioo (su d).tin c,
      0 ≤ Readings.bcoef (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) :=
    fun t ht ↦ (hW.bcoef_pos t (Ioo_subset_Icc_self ht)).le
  obtain ⟨hΘ0, hΩ0⟩ := top_planting_neg d hst
  intro t ht
  obtain ⟨h1, h2, -, -⟩ := HitsGrowth.top_amplitudes_neg_along_growth d.pd.pr d.pd.th (su d)
    (growth_solvesOn d hC hc) hac hbc hΘ0 hΩ0 t ht
  exact ⟨h1, h2⟩

/-- The top-pair part of Step G for every member of the kick family, given the vorticity bound along
the virtual growth. -/
theorem growthTopPair_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hOm : ∀ t ∈ Icc (su d).tin ((su d).tb d.pd.pr d.pd.th),
      |((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j)| ≤
        (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
          Readings.Pamp ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) /
            Readout.sigma d.pd (d.j - 1)) :
    ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)), ∀ t' : ℝ,
      GrowthTopPair d.W d.L d.P d.eps d.epsS d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
        (d.j + 1) t' := by
  intro lam hl t' _ hBJ _ hB hctrl t ht
  have hj := hst.one_le
  rw [lamDom_eq] at hl
  simp only [Nat.add_sub_cancel] at hctrl
  obtain ⟨htI, hthor, httb, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  obtain ⟨hΘ, hΩ⟩ := top_neg_along_growth d hst hC hthor t ⟨hthor.1, le_rfl⟩
  have eΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΩ := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at eΘ eΩ
  have eΘ' : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t =
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j) := by rw [eΘ, ← hxt]; rfl
  have eΩ' : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t =
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j) := by rw [eΩ, ← hxt]; rfl
  have eσ : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 1) =
      Readout.sigma d.pd (d.j - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
    rw [Nat.add_sub_cancel, hn, rec_sigma_succ, Nat.add_sub_cancel]; rfl
  refine ⟨by rw [eΘ']; exact hΘ, by rw [eΩ']; exact hΩ, ?_⟩
  change |(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t| ≤
    (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
      -((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t) /
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 1)
  rw [eΩ', eΘ', eσ]
  exact hOm t ⟨hthor.1, httb⟩

/-- For a member under the bootstrap and the growth control, the relative tilt of the newest layer
stays within `k_GD εs s` below its planting tilt `s`. -/
theorem vartheta_box_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k (d.j + 1) -
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1) t ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k (d.j + 1) -
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1) t ≤
        d.L.kGrowthDrift * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1
          d.k (d.j + 1) := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have hbox := box_recovered d hst hC hthor (BootBReadback.specVthTop_mem d.cG d.pd d.j)
  have hϑ : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1) t =
      BoxesGrowth.relTilt (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := by
    have h := rec_vartheta_eq_relTilt d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    rw [Fin.val_last] at h
    rw [h, ← hxt]; rfl
  have hs : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k (d.j + 1) =
      (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
    rw [BootBReadback.familyReadout_sTilt_succ, BootBReadback.frozen_s_eq, Fin.val_last]; rfl
  have hlo : (BoxesGrowth.specVthTop d.cG d.pd d.j).lo' =
      d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hhi : (BoxesGrowth.specVthTop d.cG d.pd d.j).hi' =
      d.cG.box.vthTopHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hf : (BoxesGrowth.specVthTop d.cG d.pd d.j).f ((su d).virtualGrowth d.pd.pr d.pd.th t) =
      BoxesGrowth.relTilt (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) := rfl
  rw [hlo, hhi, hf, hv.vthTopLoR, hv.vthTopHiR] at hbox
  rw [hϑ, hs]
  constructor
  · linarith [hbox.2]
  · linarith [hbox.1]

/-- For a member under the bootstrap and the growth control, the newest layer keeps `Θ < 0` and
`Ω < 0`. -/
theorem top_signs_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t < 0 ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t < 0 := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  obtain ⟨hΘ, hΩ⟩ := top_neg_along_growth d hst hC hthor t ⟨hthor.1, le_rfl⟩
  have eΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΩ := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at eΘ eΩ
  constructor
  · rw [eΘ]
    change ((su d).family d.pd.pr d.pd.th lam t).Theta (Fin.last d.j) < 0
    rw [hxt]; exact hΘ
  · rw [eΩ]
    change ((su d).family d.pd.pr d.pd.th lam t).Omega (Fin.last d.j) < 0
    rw [hxt]; exact hΩ

/-- The printed slope band of Step G: `Ω` divided by the planted eigen-slope times
`min (Θ, -|Θ(t_in)| / 2)` lies between `(1 - k_logcoef εs)(1 - k_eigen εs)` and
`(1 + k_logcoef εs)(1 + k_eigen εs)`. -/
theorem slopeRatio_printed_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) ≤
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t /
          (Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) /
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))) *
            min ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t)
              (-|(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))| / 2)) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t /
          (Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) /
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))) *
            min ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t)
              (-|(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1)
                ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))| / 2)) ≤
        (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  have hbox := slopeRatio_box_of_standing d hst hC hl hBJ hB hctrl ht
  simp only [← hR] at hbox
  have ht0 : R.tIn (d.j + 1) ∈ Icc (R.tIn (d.j + 1)) t' := ⟨le_rfl, ht.1.trans ht.2⟩
  have hΘ0 := (top_signs_of_standing d hst hC hl hBJ hB hctrl ht0).1
  have habs : -|R.Theta (d.j + 1) (R.tIn (d.j + 1))| / 2 =
      -(R.Pamp (d.j + 1) (R.tIn (d.j + 1)) / 2) := by
    change -|R.Theta (d.j + 1) (R.tIn (d.j + 1))| / 2 =
        -(-(R.Theta (d.j + 1) (R.tIn (d.j + 1))) / 2)
    rw [abs_of_neg hΘ0]; ring
  have hlo : d.cG.box.rLoR = (1 - d.L.kLogCoef * d.epsS) * (1 - d.L.kEigen * d.epsS) := by
    rw [hst.hcGeq]; rfl
  have hhi : d.cG.box.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hst.hcGeq]; rfl
  rw [habs, ← hlo, ← hhi]
  exact hbox

/-- The printed rates of Step G: given the rate caps, `|da / a|` and `|db / b|` are at most
`kLogCoef 𝔰` and their sum at most `2 kLogCoef εs Γ / L`. -/
theorem rates_printed_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    (hraG : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
      d.L.kLogCoef * (frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) +
        d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
          logGain d.P d.N1 d.k (d.j + 1)))
    (hrbG : RecoverGTop.rbG d ≤
      d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1))
    (hsum : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
      2 * d.L.kLogCoef * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1
        d.k (d.j + 1) /
        logGain d.P d.N1 d.k (d.j + 1))
    {t : ℝ} (ht : t ∈ Ioo ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    ∃ da db : ℝ,
      HasDerivAt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef
        d.P d.N1 d.k (d.j + 1)) da t ∧
      HasDerivAt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)) db t ∧
      |da / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t| ≤
        d.L.kLogCoef * (frakS d.P d.N1 d.k
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) +
          d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
            logGain d.P d.N1 d.k (d.j + 1)) ∧
      |db / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t| ≤
        d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
      |da / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t| +
          |db / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t| ≤
        2 * d.L.kLogCoef * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1
              d.k (d.j + 1) /
          logGain d.P d.N1 d.k (d.j + 1) := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  obtain ⟨da, db, hda, hdb, ha, hb⟩ := rates_box_of_standing d hst hC hl hBJ hB hctrl ht
  obtain ⟨hapos, hbpos⟩ := coeff_pos_of_standing d hst hC hl hBJ hB hctrl (Ioo_subset_Icc_self ht)
  simp only [← hR] at hda hdb ha hb hapos hbpos
  have ra : |da / R.acoef d.P d.N1 d.k (d.j + 1) t| ≤
      RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) := by
    rw [abs_div, abs_of_pos hapos, div_le_iff₀ hapos]; exact ha
  have rb : |db / R.bcoef d.P d.N1 (d.j + 1) t| ≤ RecoverGTop.rbG d := by
    rw [abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos]; exact hb
  exact ⟨da, db, hda, hdb, ra.trans hraG, rb.trans hrbG, (add_le_add ra rb).trans hsum⟩

/-- The growth cap rate `GamTopG` is the rate `Γ_{j+1}` of the family readout. -/
theorem GamTopG_eq_rec (d : LeafData) (lam : ℝ) :
    RecoverGTop.GamTopG d = (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k
      (d.j + 1) := by rfl

/-- The growth cap log gain `LTopG` is the log gain `L_{j+1}`. -/
theorem LTopG_eq_rec (d : LeafData) : RecoverGTop.LTopG d = logGain d.P d.N1 d.k (d.j + 1) := by rfl

/-- For `j ≥ 2`, the tilt scale `𝔰` of the family readout is the growth cap `frakSG`. -/
theorem frakS_eq_frakSG (d : LeafData) (lam : ℝ) (hj : 2 ≤ d.j) :
    frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) =
      RecoverGTop.frakSG d := by
  unfold frakS
  rw [ite_eq_right (by omega), show d.j + 1 - 1 = d.j from rfl, show d.j + 1 - 2 = d.j - 1 by omega]
  rfl

/-- At `j = 1` the tilt scale `𝔰` of the family readout is zero. -/
theorem frakS_eq_zero (d : LeafData) (lam : ℝ) (hj : d.j = 1) :
    frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) = 0 := by
  unfold frakS; rw [ite_eq_left (by omega)]

/-- The rate letters for the family readout from the growth caps, including the case `j = 1` where
both caps vanish. -/
theorem rate_letters_of_caps (d : LeafData) (hst : GenStanding d) (lam : ℝ)
    (hra : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
      d.L.kLogCoef * (RecoverGTop.frakSG d + d.epsS * RecoverGTop.GamTopG d / RecoverGTop.LTopG d))
    (hrb : RecoverGTop.rbG d ≤ d.L.kLogCoef * RecoverGTop.frakSG d)
    (hsum : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
      2 * d.L.kLogCoef * d.epsS * RecoverGTop.GamTopG d / RecoverGTop.LTopG d)
    (hzero : d.j = 1 → RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) = 0 ∧
      RecoverGTop.rbG d = 0) :
    RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
        d.L.kLogCoef * (frakS d.P d.N1 d.k
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) +
          d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
            logGain d.P d.N1 d.k (d.j + 1)) ∧
      RecoverGTop.rbG d ≤
        d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
      RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
        2 * d.L.kLogCoef * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1
          d.k (d.j + 1) /
          logGain d.P d.N1 d.k (d.j + 1) := by
  have hj := hst.one_le
  rw [← GamTopG_eq_rec d lam, ← LTopG_eq_rec d]
  refine ⟨?_, ?_, hsum⟩
  · rcases Nat.lt_or_ge d.j 2 with h1 | h2
    · have hj1 : d.j = 1 := by omega
      obtain ⟨hra0, -⟩ := hzero hj1
      rw [hra0, frakS_eq_zero d lam hj1, zero_add]
      have hk : 0 ≤ d.L.kLogCoef := hst.hL.kLogCoef_pos.le
      have hL : 0 < RecoverGTop.LTopG d :=
        lt_of_lt_of_le zero_lt_one (RecoverGTop.one_le_LTopG d hst)
      have hΓ : 0 < RecoverGTop.GamTopG d := by
        have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
          hst.sched.Gam_pos
        exact h
      have hεs := hst.hεs
      positivity
    · rw [frakS_eq_frakSG d lam h2]; exact hra
  · rcases Nat.lt_or_ge d.j 2 with h1 | h2
    · have hj1 : d.j = 1 := by omega
      obtain ⟨-, hrb0⟩ := hzero hj1
      rw [hrb0, frakS_eq_zero d lam hj1, mul_zero]
    · rw [frakS_eq_frakSG d lam h2]; exact hrb

/-- The lower cap `aLoG` on `a` written in readout quantities. -/
private theorem aLoG_eq (d : LeafData) (lam : ℝ) :
    RecoverGTop.aLoG d =
      ((1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS) *
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 1) ^ 2 *
            Real.sin ((1 - d.L.kGrowthDrift * d.epsS) *
              (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k
                (d.j + 1)) - |d.P.A0|) /
          (N d.P d.N1 (d.j + 1) * (1 + 2 * (d.L.kGrowthDrift * d.epsS))) := by rfl

/-- The upper cap `aHiG` on `a` written in readout quantities. -/
private theorem aHiG_eq (d : LeafData) (lam : ℝ) :
    RecoverGTop.aHiG d =
      (|d.P.A0| + (1 + (2 * (d.L.kAmpHold * d.epsS) + (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS)) *
            ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 1) ^
              2 / (1 - d.epsS ^ 2))) /
        (N d.P d.N1 (d.j + 1) * (1 - d.L.kGrowthDrift * d.epsS)) := by rfl

/-- The lower cap `bLoG` on `b` written in readout quantities. -/
private theorem bLoG_eq (d : LeafData) (lam : ℝ) :
    RecoverGTop.bLoG d =
      N d.P d.N1 (d.j + 1) * (1 - d.L.kGrowthDrift * d.epsS) *
          Real.sin ((1 - d.L.kGrowthDrift * d.epsS) *
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt d.P d.N1 d.k (d.j + 1)) := rfl

/-- The upper cap `bHiG` on `b` written in readout quantities. -/
private theorem bHiG_eq (d : LeafData) (lam : ℝ) :
    RecoverGTop.bHiG d =
      N d.P d.N1 (d.j + 1) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
        Real.sin ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sTilt
          d.P d.N1 d.k (d.j + 1)) := rfl

/-- The printed coefficient windows of Step G: for a member under the bootstrap and the growth
control, `a, b > 0` and both lie between explicit bounds in `σ_j²`, `sin s`, `A_0`, `N_{j+1}` and
the letters. -/
theorem coeff_printed_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    let S := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam
    let m := d.j + 1
    0 < S.acoef d.P d.N1 d.k m t ∧ 0 < S.bcoef d.P d.N1 m t ∧
      ((1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS) * S.sigma (m - 1) ^ 2 *
            Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * S.sTilt d.P d.N1 d.k m) - |d.P.A0|) /
          (N d.P d.N1 m * (1 + 2 * (d.L.kGrowthDrift * d.epsS))) ≤ S.acoef d.P d.N1 d.k m t ∧
      S.acoef d.P d.N1 d.k m t ≤
        (|d.P.A0| + (1 + (2 * (d.L.kAmpHold * d.epsS) + (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS)) *
            (S.sigma (m - 1) ^ 2 / (1 - d.epsS ^ 2))) / (N d.P d.N1 m *
              (1 - d.L.kGrowthDrift * d.epsS)) ∧
      N d.P d.N1 m * (1 - d.L.kGrowthDrift * d.epsS) *
          Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * S.sTilt d.P d.N1 d.k m) ≤
            S.bcoef d.P d.N1 m t ∧
      S.bcoef d.P d.N1 m t ≤ N d.P d.N1 m * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
        Real.sin (S.sTilt d.P d.N1 d.k m) ∧
      Real.sqrt ((N d.P d.N1 m * (1 - d.L.kGrowthDrift * d.epsS) *
            Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * S.sTilt d.P d.N1 d.k m)) /
          ((|d.P.A0| +
            (1 + (2 * (d.L.kAmpHold * d.epsS) + (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS)) *
              (S.sigma (m - 1) ^ 2 / (1 - d.epsS ^ 2))) / (N d.P d.N1 m *
                (1 - d.L.kGrowthDrift * d.epsS))))
        ≤ Real.sqrt (S.bcoef d.P d.N1 m t / S.acoef d.P d.N1 d.k m t) ∧
      Real.sqrt (S.bcoef d.P d.N1 m t / S.acoef d.P d.N1 d.k m t) ≤
        Real.sqrt ((N d.P d.N1 m * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) *
          Real.sin (S.sTilt d.P d.N1 d.k m)) /
          (((1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS) * S.sigma (m - 1) ^ 2 *
              Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * S.sTilt d.P d.N1 d.k m) - |d.P.A0|) /
            (N d.P d.N1 m * (1 + 2 * (d.L.kGrowthDrift * d.epsS))))) := by
  intro S m
  obtain ⟨hap, hbp⟩ := coeff_pos_of_standing d hst hC hl hBJ hB hctrl ht
  obtain ⟨⟨h1, h2⟩, ⟨-, h3, h4⟩, ⟨h5, h6⟩⟩ := coeff_box_of_standing d hst hC hl hBJ hB hctrl ht
  rw [← aLoG_eq d lam, ← aHiG_eq d lam, ← bLoG_eq d lam, ← bHiG_eq d lam]
  exact ⟨hap, hbp, h1, h2, h3, h4, h5, h6⟩

end AffineCore.Construction.StageAnalysis.GrowthRun
