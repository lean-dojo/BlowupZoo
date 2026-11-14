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
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN1
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# Upper recovery of growth box 1: the tilt of the new layer

We prove `GrowthTopTiltUpperStatement`, the stage-schema leaf for the upper edge of growth box 1 at
every generic stage. The box is the tilt of the new layer, recovered in
`±(phiTopR1 ϖ + phiTopR2 s)`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Protocol
  Protocol.StageSetup in
/-- At every generic stage, along any growth-phase solution from the planted state that stays in the
assumed growth bands up to a time `c ≤ t_hor`, the tilt of the new layer stays at or below the upper
edge of its recovered band `±(phiTopR1 ϖ + phiTopR2 s)`. -/
theorem GrowthTopTiltUpperStatement.proof : GrowthTopTiltUpperStatement := by
  intro d hst hn c hc x hx hx0 hIn t ht
  have hL := RecoverGParent.recordOf_growth_eq d d.pd hst.one_le
  rw [Leaves.GrowthTopTiltLowerStatement.get_eq
      d.cG d.pd d.j _ hL hn]
  exact (RecoverGTop.phiTop_window_of d hst (RecoverGTop.chartBudgetG_of_standing d hst)
    (RecoverGTop.vthTopSignsG_of_standing d hst) ⟨hx, hx0, hIn⟩ t ht).2

end Leaves
end AffineCore
