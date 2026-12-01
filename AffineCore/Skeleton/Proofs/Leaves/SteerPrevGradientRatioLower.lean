/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Proofs.Leaves.SteerPrevLogLengthDriftLower

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSDrift
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.SteerCoreBudgets
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevGradientRatioUpper
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding

/-!
# Lower recovery of steer box 6: the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer

We prove `SteerPrevGradientRatioLowerStatement`, the stage-schema leaf for the lower edge of steer
box 6 at every generic stage. The box is the gradient ratio `Aamp / σ_{j-1}^2` of the previous
layer, recovered in `1 ± aPrevTolR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.SteerPrevGradientRatioUpperStatement Leaves.SteerPrevLogLengthDriftLowerStatement
    Skeleton.StageAux
  Skeleton.StageAux.BoxesGeneric Skeleton.StageAux.RecoverSDrift Protocol Protocol.StageSetup in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer stays at or above the
lower edge of its recovered band `1 ± aPrevTolR`. -/
theorem SteerPrevGradientRatioLowerStatement.proof :
    SteerPrevGradientRatioLowerStatement := by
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
    hst.boxFacts.strictB.aPrevTolR_le_one hcarry.1 hcarry.2 t ht).1

end AffineCore.Leaves
