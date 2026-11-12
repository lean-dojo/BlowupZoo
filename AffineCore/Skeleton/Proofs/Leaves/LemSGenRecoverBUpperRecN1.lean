/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN1

/-!
# Upper recovery of blend box 1: the tilt of the top layer

We prove `BlendTopTiltUpperStatement`, the stage-schema leaf for the upper edge of blend box 1 at
every generic stage. The box is the tilt of the top layer, recovered in
`[phiTopLoR s, phiTopHiR s]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendTopTiltLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the tilt of the top layer stays at or below the upper edge of its recovered band `[phiTopLoR
s, phiTopHiR s]`. It is derived from `BlendPrevTiltUpperStatement.proof`,
`BlendPrevTiltLowerStatement.proof`, `BlendTopRelTiltUpperStatement` and
`BlendTopRelTiltLowerStatement`. -/
theorem BlendTopTiltUpperStatement.proof (h2u : BlendTopRelTiltUpperStatement)
    (h2l : BlendTopRelTiltLowerStatement) :
    BlendTopTiltUpperStatement := by
  intro d hst
  have hbudLo := hst.initBS.b1_phiTop_lo_drift
  have hbudHi := hst.initBS.b1_phiTop_hi_drift
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (phiTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst
    h2u h2l hbudLo hbudHi hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves
