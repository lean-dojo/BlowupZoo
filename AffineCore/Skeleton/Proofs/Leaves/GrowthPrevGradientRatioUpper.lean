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

/-!
# Upper recovery of growth box 6: the gradient ratio `Aamp / σ^2` of the previous layer

We prove `GrowthPrevGradientRatioUpperStatement`, the stage-schema leaf for the upper edge of growth
box 6 at every generic stage. The box is the gradient ratio `Aamp / σ^2` of the previous layer,
recovered in `1 ± aPrevR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.RecoverGParent Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the gradient ratio `Aamp / σ^2` of the previous layer
stays at or below the upper edge of its recovered band `1 ± aPrevR`. -/
theorem GrowthPrevGradientRatioUpperStatement.proof : GrowthPrevGradientRatioUpperStatement := by
  intro d hst
  have hj := hst.one_le
  have hcb : ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hab : AratioPrevBudget d := RecoverGBudgetsOfStanding.aratioPrevBudget_of_standing d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hj; simp at this; omega⟩
  dsimp only [LeafData.pd]
  intro hn c _ x hx hx0 hIn t ht
  have hw := ampRatioPrev_window_of _ hst hab ⟨hx, hx0, hIn⟩ ht
  change (specAPrev cG (protocolData W.CS P N1 k) (j + 1)).f (x t) ≤
    (specAPrev cG (protocolData W.CS P N1 k) (j + 1)).hi'
  exact hw.2

end Leaves
end AffineCore
