/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.BlendPrevGradientRatioUpper

/-!
# Lower recovery of blend box 6: the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer

We prove `BlendPrevGradientRatioLowerStatement`, the stage-schema leaf for the lower edge of blend
box 6 at every generic stage. The box is the gradient ratio `Aamp / σ_{j-1}^2` of the previous
layer, recovered in `1 ± aPrevTolR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open Leaves.BlendPrevGradientRatioUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer stays at or above the lower edge
of its recovered band `1 ± aPrevTolR`. -/
theorem BlendPrevGradientRatioLowerStatement.proof : BlendPrevGradientRatioLowerStatement := by
  intro d hst
  have hprev := hst.initBS.b1_aPrevTolA_lt_one
  have hold := hst.initBS.b1_aOldTolA_le_one
  have hbudLo := hst.initBS.b1_aPrev_drift_lo
  have hbudHi := hst.initBS.b1_aPrev_drift_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (aratioPrev_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hprev hold
    hbudLo hbudHi hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves

end
