/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Proofs.Leaves.TrackLettersRec

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBUpperRecN8

/-!
# Lower recovery of blend box 8: the slope ratio `Ω / (u*₀ Θ)` of the top layer

We prove `BlendTopSlopeRatioLowerStatement`, the stage-schema leaf for the lower edge of blend box 8
at every generic stage. The box is the slope ratio `Ω / (u*₀ Θ)` of the top layer, recovered in
`[rLoR, rHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendTopSlopeRatioUpperStatement AffineCore.Skeleton.StageAux in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the slope ratio `Ω / (u*₀ Θ)` of the top layer stays at or above the lower edge of its
recovered band `[rLoR, rHiR]`. It is derived from `BlendPrevTiltUpperStatement.proof`,
`BlendPrevTiltLowerStatement.proof`, `BlendPrevVorticityUpperStatement.proof`,
`BlendPrevVorticityLowerStatement.proof`, `TrackLettersRec.proof` and `SlopeBandTaRec`. -/
theorem BlendTopSlopeRatioLowerStatement.proof (hSB : SlopeBandTaRec) :
    BlendTopSlopeRatioLowerStatement := by
  intro d hst
  have hLet := TrackLettersRec.proof d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (slopeRatioB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst
    hLet hSB hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves

end
