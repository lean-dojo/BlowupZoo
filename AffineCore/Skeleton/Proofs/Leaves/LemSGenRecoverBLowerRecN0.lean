/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN0

/-!
# Lower recovery of blend box 0: the tilt of the previous layer

We prove `BlendPrevTiltLowerStatement`, the stage-schema leaf for the lower edge of blend box 0 at
every generic stage. The box is the tilt of the previous layer, recovered in `±phiPrevR s`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendPrevTiltUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the tilt of the previous layer stays at or above the lower edge of its recovered band
`±phiPrevR s`. -/
theorem BlendPrevTiltLowerStatement.proof : BlendPrevTiltLowerStatement := by
  intro d hst
  have hcb := Skeleton.StageAux.ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst
  have hbud :=
    And.intro hst.initBS.b1_phiPrev_alpha
        (And.intro hst.initBS.b1_phiPrev_f0 hst.initBS.b1_phiPrev_cone)
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (phiPrevB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hcb hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves

end
