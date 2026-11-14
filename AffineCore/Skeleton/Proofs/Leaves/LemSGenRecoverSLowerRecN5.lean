/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSDrift
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Framework.StageAux.SteerCoreBudgets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.SteerSlopeAlong
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Lower recovery of steer box 5: the drift of `ρ` of the previous layer since planting

We prove `SteerPrevLogLengthDriftLowerStatement`, the stage-schema leaf for the lower edge of steer
box 5 at every generic stage. The box is the drift of `ρ` of the previous layer since planting,
recovered in `±rhoDriftPrevR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace SteerPrevLogLengthDriftLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- At a stage `j ≥ 1` entry 5 of the steer list of `recordOf` is the carried `ρ` drift box
`specRhoDriftPrev`. -/
theorem s5l_recordOf_steer_get (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hn : 5 < ((recordOf d).steer pd j).length) :
    ((recordOf d).steer pd j).get ⟨5, hn⟩ = specRhoDriftPrev d.cS.carried pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact steerList_get_five d.cS pd (j' + 1) hn

/-- Along a steering curve that starts from the recovered blend state, the blend boxes hold at its
  start, the steer boxes hold along it, the charts stay positive and every ramp is at most one. -/
theorem steerFrame_of_standing (d : LeafData) (hst : GenStanding d) :
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    (∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
      (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
      ((recordOf d).bBoxes pd d.j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
    ∀ l c : ℝ, ∀ x : ℝ → StageState (d.j + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, ((recordOf d).sBoxes pd d.j).InAssumed (x t)) →
      (blendBoxes d.cB pd d.j).InRecovered (x (Sset.t1 pd.pr pd.th)) ∧
      (∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes d.cS pd d.j).InAssumed (x s)) ∧
      (∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) c, ∀ kk : Fin (d.j + 1), kk ≤ prevIdx d.j →
        0 < Readings.zeta Sset.P (x s) kk 1) ∧
      (∀ s ∈ Ioo (Sset.t1 pd.pr pd.th) c, ∀ kk : Fin (d.j + 1), kk < prevIdx d.j →
        |Readings.ramp pd.pr.eta Sset.P s kk| ≤ 1) := by
  intro pd Sset hG hGsol heq hpre hB l c x hx hx1 hass
  have hj := hst.one_le
  have hbl := Skeleton.ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
  have hGam : 0 < (setupAt d.pd d.j).inp.Gam := by
    have h := hst.sched.Gam_pos
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
    dsimp only [LeafData.S] at h
    rw [hn] at h ⊢
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at h
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  have hta : Sset.ta pd.pr pd.th ≤ Sset.t1 pd.pr pd.th := by
    change Sset.ta pd.pr pd.th ≤ Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam
    have : 0 ≤ Sset.inp.blendLen / Sset.inp.Gam := by
      rw [show Sset.inp.blendLen = 1 from hbl]; exact (div_pos one_pos hGam).le
    linarith
  have hB1 : (blendBoxes d.cB pd d.j).InRecovered (x (Sset.t1 pd.pr pd.th)) := by
    rw [hx1, ← Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d pd hj]; exact hB
        _ ⟨hta, le_rfl⟩
  have hassS : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes d.cS pd d.j).InAssumed (x s) := by
    intro s hs; rw [← SteerSlopeAlong.recordOf_sBoxes_pos d pd hj]; exact hass s hs
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.control pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th l))) (Sset.U pd.th)
      (Sset.t1 pd.pr pd.th) c x := hx
  have hch1 := RecoverSChiWGlue.charts_along_preSteer d hst
      (RecoverGTop.chartBudgetG_of_standing d hst)
    (ChartBudgetsOfStanding.blendChartBudgetR_of_standing d hst) ⟨hG, hGsol, heq, hpre, hB⟩
    (RecoverSChiWGlue.ta_mem_of_standing d hst) hta _ ⟨hta, le_rfl⟩
  have hchartAll := SteerCharts.charts_persist_steer hcbS hst.thNonneg.len hst.thNonneg.det
    hx' hassS (by rw [hx1]; exact hch1)
  refine ⟨hB1, hassS, fun s hs kk _ ↦ hchartAll s (Ioo_subset_Icc_self hs) kk, ?_⟩
  intro s _ kk _
  change |d.P.eta (Sset.P.Gam kk * (s - Sset.P.tin kk))| ≤ 1
  have hP := hst.hP
  have h0 : ∀ u : ℝ, 0 ≤ d.P.eta u := fun u ↦ by
    rcases le_or_gt u 0 with h | h
    · rw [hP.eta_zero u h]
    · rw [← hP.eta_zero 0 le_rfl]; exact hP.eta_mono h.le
  have h1 : ∀ u : ℝ, d.P.eta u ≤ 1 := fun u ↦ by
    rcases le_or_gt 1 u with h | h
    · rw [hP.eta_one u h]
    · rw [← hP.eta_one 1 le_rfl]; exact hP.eta_mono h.le
  rw [abs_le]
  exact ⟨by linarith [h0 (Sset.P.Gam kk * (s - Sset.P.tin kk))], h1 _⟩

end SteerPrevLogLengthDriftLowerStatement

open Leaves.SteerPrevLogLengthDriftLowerStatement Skeleton.StageAux Skeleton.StageAux.BoxesGeneric
    Skeleton.StageAux.RecoverSDrift
  Protocol Protocol.StageSetup in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the drift of `ρ` of the previous layer since planting stays at or above the lower edge
of its recovered band `±rhoDriftPrevR`. -/
theorem SteerPrevLogLengthDriftLowerStatement.proof :
    SteerPrevLogLengthDriftLowerStatement := by
  intro d hst
  have hj := hst.one_le
  intro hn hG hGsol _ heq hpre hB l _ c hc x hx hx1 hass t ht
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  rw [s5l_recordOf_steer_get d d.pd hj hn]
  obtain ⟨hB1, hassS, hchart, hramp⟩ :=
    steerFrame_of_standing d hst hG hGsol heq hpre hB l c x hx hx1 hass
  exact (rhoDriftPrev_steer_of_boxes hst.thNonneg hx hc hB1 hassS hchart hramp
    hcbS.vthOldLo_nonneg (fun l hl ↦ hcbS.scale_nonneg l hl)
      (SteerCoreBudgets.carry_rho_of_standing d hst) t ht).1

end AffineCore.Leaves
