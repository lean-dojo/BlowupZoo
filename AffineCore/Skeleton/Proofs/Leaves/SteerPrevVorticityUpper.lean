/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSFrame

/-!
# Upper recovery of steer box 3: the vorticity `Ω` of the previous layer

We prove `SteerPrevVorticityUpperStatement`, the stage-schema leaf for the upper edge of steer box 3
at every generic stage. The box is the vorticity `Ω` of the previous layer, recovered in
`[omPrevLoR σ_{j-1}, omPrevHiR σ_{j-1}]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the vorticity `Ω` of the previous layer stays at or below the upper edge of its
recovered band `[omPrevLoR σ_{j-1}, omPrevHiR σ_{j-1}]`. It is derived from
`SteerPrevNormVorticityUpperStatement`. -/
theorem SteerPrevVorticityUpperStatement.proof (h8u : SteerPrevNormVorticityUpperStatement) :
    SteerPrevVorticityUpperStatement := by
  intro d hst
  have hbud : d.cS.wHiR ≤ d.cS.omPrevHiR := by
    rw [hst.hcSeq]
    exact le_rfl
  have h8 := h8u d hst
  have hsig := hst.boxFacts.scales.sig
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd] at h8 hsig hbud ⊢
  intro hn hG hGsol hhit hEq hpre hB l hl c hc x hx hx0 hA t ht
  have hn8 : 8 < (steerList cS (Protocol.protocolData W.CS P N1 k) (j + 1)).length := by
    rw [length_steerList]; omega
  have hw := h8 hn8 hG hGsol hhit hEq hpre hB l hl c hc x hx hx0 hA t ht
  have hw' : (x t).Omega (prevIdx (j + 1)) / sigAt (Protocol.protocolData W.CS P N1 k) (j + 1 - 1) ≤
      cS.wHiR :=
    hw
  change (specOmegaPrevS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).f (x t) ≤
    (specOmegaPrevS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).hi'
  change (x t).Omega (prevIdx (j + 1)) ≤
      cS.omPrevHiR * sigAt (Protocol.protocolData W.CS P N1 k) (j + 1 - 1)
  rw [Nat.add_sub_cancel] at hw' ⊢
  exact RecoverSFrame.omegaPrev_upper_of (hsig j le_rfl) hw' hbud

end AffineCore.Leaves
