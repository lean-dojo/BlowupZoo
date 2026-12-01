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
import AffineCore.Skeleton.Framework.StageAux.SteerCoreBudgets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevLogLengthDriftLower
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding

/-!
# Upper recovery of steer box 6: the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer

We prove `SteerPrevGradientRatioUpperStatement`, the stage-schema leaf for the upper edge of steer
box 6 at every generic stage. The box is the gradient ratio `Aamp / σ_{j-1}^2` of the previous
layer, recovered in `1 ± aPrevTolR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace SteerPrevGradientRatioUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- At a stage `j ≥ 1` entry 6 of the steer list of `recordOf` is the carried gradient ratio box
`specAratioPrev`. -/
theorem s6u_recordOf_steer_get (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hn : 6 < ((recordOf d).steer pd j).length) :
    ((recordOf d).steer pd j).get ⟨6, hn⟩ = specAratioPrev d.cS.carried pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact steerList_get_six d.cS pd (j' + 1) hn

/-- The frequency of the previous layer is positive when `N₁ > 1`. -/
theorem s6u_Nlay_prev_pos (d : LeafData) (hj : 1 ≤ d.j) (hN1 : 1 < d.N1) :
    0 < (setupAt d.pd d.j).P.Nlay (prevIdx d.j) := by
  have h := Skeleton.ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k d.j (d.j - 1) (by omega)
  have hsucc : d.j - 1 + 1 = d.j := by omega
  rw [hsucc] at h
  have hle := Construction.Cascade.OrderChoice.one_le_N d.P hN1.le d.j hj
  change 0 < (Readout.stageOut d.pd d.j).P.Nlay ⟨d.j - 1, by omega⟩
  unfold LeafData.pd
  rw [h]
  linarith

/-- In standing the assumed tolerance `aPrevTolA` of the carried gradient ratio is at most `1/2`. -/
theorem s6u_aPrevTolA_le_half (d : LeafData) (hst : GenStanding d) :
    d.cS.carried.aPrevTolA ≤ 1 / 2 := by
  rw [hst.hcSeq]
  change 2 * steerAPrevTol d.W d.L d.epsS ≤ 1 / 2
  unfold steerAPrevTol blendAPrevTol growthAPrevTol
  have hεs := hst.hεs
  have hdom := hst.hDom.kEpsA_dom2
  have hhalf := hst.hsmall.aPrevTol_half
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
  have hk3 := hst.hL.kARate_pos
  have hk4 := hst.hL.kEpsA_pos
  have hy0 : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
  have hx0 : 0 ≤ d.L.kEpsA * d.epsS := by positivity
  have hb : (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS ≤
      d.L.kEpsA * d.epsS - 3 * (d.L.kARate * d.W.CT * d.epsS) := by nlinarith
  have hexp : Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤ 1 + 2 * (d.L.kARate * d.W.CT * d.epsS) := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := d.L.kARate * d.W.CT * d.epsS)
      (by rw [abs_of_nonneg hy0]; linarith)
    have h' := (abs_le.mp h).2
    nlinarith
  have h1 : (1 + ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS)) *
      Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤
      (1 + (d.L.kEpsA * d.epsS - 3 * (d.L.kARate * d.W.CT * d.epsS))) *
        (1 + 2 * (d.L.kARate * d.W.CT * d.epsS)) :=
    mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
  nlinarith

end SteerPrevGradientRatioUpperStatement

open Leaves.SteerPrevGradientRatioUpperStatement Leaves.SteerPrevLogLengthDriftLowerStatement
    Skeleton.StageAux
  Skeleton.StageAux.BoxesGeneric Skeleton.StageAux.RecoverSDrift Protocol Protocol.StageSetup in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer stays at or below the
upper edge of its recovered band `1 ± aPrevTolR`. -/
theorem SteerPrevGradientRatioUpperStatement.proof :
    SteerPrevGradientRatioUpperStatement := by
  intro d hst
  have hj := hst.one_le
  intro hn hG hGsol _ heq hpre hB l _ c hc x hx hx1 hass t ht
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  rw [s6u_recordOf_steer_get d d.pd hj hn]
  obtain ⟨hB1, hassS, hchart, hramp⟩ :=
    steerFrame_of_standing d hst hG hGsol heq hpre hB l c x hx hx1 hass
  have htolR : 0 ≤ 1 + d.cB.carried.aPrevTolR := by
    have h := (anchors_of_blendRecovered hB1).2
    linarith [h.1, h.2]
  have hcarry := SteerCoreBudgets.carry_a_of_standing d hst (s6u_aPrevTolA_le_half d hst) htolR
  exact (AratioPrev_steer_of_boxes hst.thNonneg hx hc hB1 hassS hchart hramp
    hcbS.vthOldLo_nonneg (fun l hl ↦ hcbS.scale_nonneg l hl) hj
    hst.boxFacts.scales.sig hst.boxFacts.strictS.aPrevTolA_lt_one (s6u_Nlay_prev_pos d hj hst.hN1)
    hst.boxFacts.strictB.aPrevTolR_le_one hcarry.1 hcarry.2 t ht).2

end AffineCore.Leaves
