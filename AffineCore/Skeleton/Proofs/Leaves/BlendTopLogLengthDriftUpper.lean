/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.BlendTopLogLengthDriftLower

/-!
# Upper recovery of blend box 4: the drift of `ρ` of the top layer since the start of the blend

We prove `BlendTopLogLengthDriftUpperStatement`, the stage-schema leaf for the upper edge of blend
box 4 at every generic stage. The box is the drift of `ρ` of the top layer since the start of the
blend, recovered in `±rhoTopDriftR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendTopLogLengthDriftLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the drift of `ρ` of the top layer since the start of the blend stays at or below the upper
edge of its recovered band `±rhoTopDriftR`. -/
theorem BlendTopLogLengthDriftUpperStatement.proof : BlendTopLogLengthDriftUpperStatement := by
  intro d hst
  have hbud := hst.initBS.b1_rhoTop_drift
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (rhoDriftTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves

end
