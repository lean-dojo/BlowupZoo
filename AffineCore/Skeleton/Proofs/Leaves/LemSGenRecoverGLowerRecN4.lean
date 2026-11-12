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
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Lower recovery of growth box 4: the covector length `‖ζ‖` of the new layer

We prove `GrowthTopLengthLowerStatement`, the stage-schema leaf for the lower edge of growth box 4
at every generic stage. The box is the covector length `‖ζ‖` of the new layer, recovered in
`[chiLoR, chiHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.RecoverGParent Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the covector length `‖ζ‖` of the new layer stays at
or above the lower edge of its recovered band `[chiLoR, chiHiR]`. -/
theorem GrowthTopLengthLowerStatement.proof : GrowthTopLengthLowerStatement := by
  intro d hst
  have hj := hst.one_le
  have hcb : ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hchi : ChiBudget d := ⟨hst.growthFacts.b1_chi_hi, hst.growthFacts.b1_chi_lo⟩
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hj; simp at this; omega⟩
  dsimp only [LeafData.pd]
  intro hn c hc x hx hx0 hIn t ht
  have hw := zetaLenTop_window_of _ hst hcb hchi hc ⟨hx, hx0, hIn⟩ ht
  change (specChi cG (protocolData W.CS P N1 k) (j + 1)).lo' ≤
    (specChi cG (protocolData W.CS P N1 k) (j + 1)).f (x t)
  exact hw.1

end Leaves
end AffineCore
