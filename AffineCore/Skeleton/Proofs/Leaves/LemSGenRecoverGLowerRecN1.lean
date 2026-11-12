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
# Lower recovery of growth box 1: the tilt of the new layer

We prove `GrowthTopTiltLowerStatement`, the stage-schema leaf for the lower edge of growth box 1 at
every generic stage. The box is the tilt of the new layer, recovered in
`±(phiTopR1 ϖ + phiTopR2 s)`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves
namespace GrowthTopTiltLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol Protocol.StageSetup
  Protocol.StageSetup.Boxes

/-- Entry 1 of the growth list is the tilt box `specPhiTop` of the new layer. -/
theorem get_eq (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (L : List (BoxSpec j)) (hL : L = growthList c pd j) (hn : 1 < L.length) :
    L.get ⟨1, hn⟩ = specPhiTop c pd j := by
  subst hL; rfl

end GrowthTopTiltLowerStatement

open Leaves.GrowthTopTiltLowerStatement Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the tilt of the new layer stays at or above the lower
edge of its recovered band `±(phiTopR1 ϖ + phiTopR2 s)`. -/
theorem GrowthTopTiltLowerStatement.proof : GrowthTopTiltLowerStatement := by
  intro d hst hn c hc x hx hx0 hIn t ht
  have hL := RecoverGParent.recordOf_growth_eq d d.pd hst.one_le
  rw [get_eq d.cG d.pd d.j _ hL hn]
  exact (RecoverGTop.phiTop_window_of d hst (RecoverGTop.chartBudgetG_of_standing d hst)
    (RecoverGTop.vthTopSignsG_of_standing d hst) ⟨hx, hx0, hIn⟩ t ht).1

end Leaves
end AffineCore
