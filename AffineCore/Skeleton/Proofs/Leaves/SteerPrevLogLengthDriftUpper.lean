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
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevLogLengthDriftLower
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding

/-!
# Upper recovery of steer box 5: the drift of `ρ` of the previous layer since planting

We prove `SteerPrevLogLengthDriftUpperStatement`, the stage-schema leaf for the upper edge of steer
box 5 at every generic stage. The box is the drift of `ρ` of the previous layer since planting,
recovered in `±rhoDriftPrevR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.SteerPrevLogLengthDriftLowerStatement Skeleton.StageAux Skeleton.StageAux.BoxesGeneric
  Skeleton.StageAux.RecoverSDrift Protocol Protocol.StageSetup in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the drift of `ρ` of the previous layer since planting stays at or below the upper edge
of its recovered band `±rhoDriftPrevR`. -/
theorem SteerPrevLogLengthDriftUpperStatement.proof :
    SteerPrevLogLengthDriftUpperStatement := by
  intro d hst
  have hj := hst.one_le
  intro hn hG hGsol _ heq hpre hB l _ c hc x hx hx1 hass t ht
  have hcbS := ChartBudgetsOfStanding.steerChartBudget_of_standing d hst
  rw [s5l_recordOf_steer_get d d.pd hj hn]
  obtain ⟨hB1, hassS, hchart, hramp⟩ :=
    steerFrame_of_standing d hst hG hGsol heq hpre hB l c x hx hx1 hass
  exact (rhoDriftPrev_steer_of_boxes hst.thNonneg hx hc hB1 hassS hchart hramp
    hcbS.vthOldLo_nonneg (fun l hl ↦ hcbS.scale_nonneg l hl)
      (SteerCoreBudgets.carry_rho_of_standing d hst) t ht).2

end AffineCore.Leaves
