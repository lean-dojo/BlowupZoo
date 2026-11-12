/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7

/-!
# Upper recovery of blend box 7: the amplitude `-Θ` of the top layer over its target

We prove `BlendTopAmplitudeUpperStatement`, the stage-schema leaf for the upper edge of blend box 7
at every generic stage. The box is the amplitude `-Θ` of the top layer over its target, recovered in
`[pTopLoR, pTopHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

open Set

namespace AffineCore.Leaves

/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the amplitude `-Θ` of the top layer over its target stays at or below the upper edge of its
recovered band `[pTopLoR, pTopHiR]`. -/
theorem BlendTopAmplitudeUpperStatement.proof : BlendTopAmplitudeUpperStatement := by
  intro d hst hn hgrow hxg hhit c hc x hx hxa hA t ht
  exact (pampTopB_bounds_of_blendAssumed d hst hn hgrow hxg hhit c hc x hx hxa hA t ht).2

end AffineCore.Leaves
