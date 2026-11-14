/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN9

/-!
# Lower recovery of blend box 9: the stirring angle `ψ`

We prove `BlendStirringAngleLowerStatement`, the stage-schema leaf for the lower edge of blend box 9
at every generic stage. The box is the stirring angle `ψ`, recovered in `(1 ± psiTolR) s*`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Leaves.BlendStirringAngleUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the stirring angle `ψ` stays at or above the lower edge of its recovered band `(1 ± psiTolR)
s*`. -/
theorem BlendStirringAngleLowerStatement.proof : BlendStirringAngleLowerStatement := by
  intro d hst
  obtain ⟨htol, hbud⟩ := Skeleton.StageAux.RecoverPsiGlue.psi_facts_blend d hst
  dsimp only [LeafData.pd] at htol hbud
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (psiB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst htol hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end Leaves
end AffineCore
