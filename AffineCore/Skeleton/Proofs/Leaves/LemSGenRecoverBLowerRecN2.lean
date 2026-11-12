/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN2

/-!
# Lower recovery of blend box 2: the relative tilt `ϑ` of the top layer

We prove `BlendTopRelTiltLowerStatement`, the stage-schema leaf for the lower edge of blend box 2 at
every generic stage. The box is the relative tilt `ϑ` of the top layer, recovered in
`ϑ(t_a) ± vthTopDriftR s`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendTopRelTiltUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the relative tilt `ϑ` of the top layer stays at or above the lower edge of its recovered band
`ϑ(t_a) ± vthTopDriftR s`. It is derived from `BlendPrevVorticityUpperStatement` and
`BlendPrevVorticityLowerStatement`. -/
theorem BlendTopRelTiltLowerStatement.proof (h3u : BlendPrevVorticityUpperStatement)
    (h3l : BlendPrevVorticityLowerStatement) : BlendTopRelTiltLowerStatement := by
  intro d hst
  have hcb := Skeleton.StageAux.ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  simp only [LeafData.pd] at hcb
  have hbud := hst.initBS.b1_vthTop_drift_blend
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (varthetaTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst h3u h3l
    hcb hbud hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves
