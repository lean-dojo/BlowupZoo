/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN2

/-!
# Lower recovery of steer box 2: the relative tilt `ϑ` of the top layer

We prove `SteerTopRelTiltLowerStatement`, the stage-schema leaf for the lower edge of steer box 2 at
every generic stage. The box is the relative tilt `ϑ` of the top layer, recovered in
`[vthTopLoR s, vthTopHiR s]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Leaves.SteerTopRelTiltUpperStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the relative tilt `ϑ` of the top layer stays at or above the lower edge of its
recovered band `[vthTopLoR s, vthTopHiR s]`. -/
theorem SteerTopRelTiltLowerStatement.proof : SteerTopRelTiltLowerStatement := by
  intro d hst
  have hq := hst.boxFacts.strictS.chiSharpLoA_pos
  have hvlo := hst.boxFacts.steerScale.vthTopLo_ge
  have hvhi := hst.boxFacts.steerScale.vthTopHi_le
  have hbudlo := hst.initBS.a3_vthTop_lo
  have hbudhi := hst.initBS.a3_vthTop_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  obtain ⟨hz1x, hlen0, htop⟩ := planting C W P N1 k j hst.hH
    (hst.idx (j + 1) (by dsimp only; omega)).2
  intro hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  exact (varthetaTopS_bounds_of_steerAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hq hvlo
    hvhi hbudlo hbudhi hz1x hlen0 htop hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht).1

end Leaves
end AffineCore
