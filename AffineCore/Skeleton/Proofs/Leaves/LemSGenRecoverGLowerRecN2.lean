/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Lower recovery of growth box 2: the relative tilt `ϑ` of the new layer

We prove `GrowthTopRelTiltLowerStatement`, the stage-schema leaf for the lower edge of growth box 2
at every generic stage. The box is the relative tilt `ϑ` of the new layer, recovered in
`[vthTopLoR s, vthTopHiR s]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves
namespace GrowthTopRelTiltLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol Protocol.StageSetup
  Protocol.StageSetup.Boxes

/-- Entry 2 of the growth list is the relative tilt box `specVthTop` of the new layer. -/
theorem get_eq (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (L : List (BoxSpec j)) (hL : L = growthList c pd j) (hn : 2 < L.length) :
    L.get ⟨2, hn⟩ = specVthTop c pd j := by
  subst hL; rfl

end GrowthTopRelTiltLowerStatement

open Leaves.GrowthTopRelTiltLowerStatement Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the relative tilt `ϑ` of the new layer stays at or
above the lower edge of its recovered band `[vthTopLoR s, vthTopHiR s]`. -/
theorem GrowthTopRelTiltLowerStatement.proof : GrowthTopRelTiltLowerStatement := by
  intro d hst hn c hc x hx hx0 hIn t ht
  have hL := RecoverGParent.recordOf_growth_eq d d.pd hst.one_le
  rw [get_eq d.cG d.pd d.j _ hL hn]
  exact (RecoverGTop.vthTop_window_of d hst (RecoverGTop.chartBudgetG_of_standing d hst)
    ⟨RecoverGTop.vthTopSignsG_of_standing d hst, hst.growthFacts.b1_vthTop_drift⟩ hc
      ⟨hx, hx0, hIn⟩ t
    ht).1

end Leaves
end AffineCore
