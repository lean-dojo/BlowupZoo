/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN1

/-!
# Lower recovery of steer box 1: the tilt of the top layer

We prove `SteerTopTiltLowerStatement`, the stage-schema leaf for the lower edge of steer box 1 at
every generic stage. The box is the tilt of the top layer, recovered in
`±(phiTopVarpiR ϖ + phiTopSR s)`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Leaves.SteerTopTiltUpperStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the tilt of the top layer stays at or above the lower edge of its recovered band
`±(phiTopVarpiR ϖ + phiTopSR s)`. -/
theorem SteerTopTiltLowerStatement.proof : SteerTopTiltLowerStatement := by
  intro d hst
  have hq := hst.boxFacts.strictS.chiSharpLoA_pos
  have hbud := hst.initBS.a3_phiTop
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  exact (phiTopS_bounds_of_steerAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hq hbud
    hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht).1

end Leaves
end AffineCore
