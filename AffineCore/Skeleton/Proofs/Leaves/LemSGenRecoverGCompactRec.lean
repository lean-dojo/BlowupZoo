/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAux.HitsStanding

/-!
# Compact recovery of the growth boxes

We prove `LemSGenRecoverGCompactRec`, the stage-schema leaf that keeps every growth-phase solution
of a generic stage inside the compact set `growthC` of its boxes while it stays in the assumed
bands: `|ψ|` below its cap and, for each layer, `det M = 1`, `‖M‖` below its cap, the length and
vertical component of the covector in range and `|Θ|`, `|Ω|` below their caps.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux Skeleton.StageAux.RecoverGParent
  Skeleton.StageAux.RecoverGBudgetsOfStanding in
/-- At every generic stage, every growth-phase solution from the planted state that stays in the
assumed growth bands up to `c ≤ t_hor` stays in the compact set of the growth boxes. -/
theorem LemSGenRecoverGCompactRec.proof : LemSGenRecoverGCompactRec := by
  intro d hst
  unfold AtStage.RecoverGCompact
  intro pd Sset c hc x hx hx0 hass t ht
  have hcb : ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hϑ : ∀ s ∈ Set.Icc (Protocol.Readout.stageSetup d.pd d.j).tin c,
      d.cG.box.vthTopLoR * Protocol.Readout.tiltS d.pd d.j ≤
        BoxesGrowth.relTilt (Protocol.Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) := by
    intro s hs
    have h :=
      (RecoverGTop.vthTop_window_of d hst hcb (vthTopBudget_of_standing d hst) hc
          ⟨hx, hx0, hass⟩ s hs).1
    have e : (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
        Protocol.Readout.tiltS d.pd d.j := by rfl
    rw [← e]
    exact h
  have hAfl : ∀ s ∈ Set.Icc (Protocol.Readout.stageSetup d.pd d.j).tin c,
      (1 - d.cG.box.aPrevR) * Protocol.Readout.sigma d.pd (d.j - 1) ^ 2 ≤
        Readings.Aamp (Protocol.Readout.stageSetup d.pd d.j).P (x s) (BoxesGrowth.prevIdx d.j) :=
    fun s hs ↦ Aprev_floor_of d hst (aratioPrevBudget_of_standing d hst) ⟨hx, hx0, hass⟩ hs
  have h := compact_of d hst (compactBudget_of_standing d hst) hcb (zetaBudget_of_standing d hst)
    (psiCapBudget_of_standing d hst) (normBudget_of_standing d hst)
    (thetaOldBudgetFine_of_standing d hst) (topBudget_of_standing d hst) hc ⟨hx, hx0, hass⟩
    (topSignsBudget_of_standing d hst) hϑ hAfl ht
  rw [HitsStanding.recordOf_gBoxes_of_one_le d pd hst.one_le]
  exact h

end AffineCore.Leaves
