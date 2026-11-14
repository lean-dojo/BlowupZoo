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
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN4

/-!
# Lower recovery of steer box 4: the covector length `‖ζ‖` of the top layer

We prove `SteerTopLengthLowerStatement`, the stage-schema leaf for the lower edge of steer box 4 at
every generic stage. The box is the covector length `‖ζ‖` of the top layer, recovered in
`[lenLoR, lenHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Protocol.StageSetup
  AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the covector length `‖ζ‖` of the top layer stays at or above the lower edge of its
recovered band `[lenLoR, lenHiR]`. -/
theorem SteerTopLengthLowerStatement.proof : SteerTopLengthLowerStatement := by
  intro d hst
  have hchiLo := hst.initBS.s_chiLo_pos
  have hr0 := hst.boxFacts.strictS.chiSharpLoA_pos.le
  have hbud := hst.initBS.s_len_lo
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd] at hchiLo hr0 hbud ⊢
  intro hn hG _ _ _ hpre hB l _ c _ x _ _ hA t ht
  obtain ⟨hχ1, hlo, -⟩ :=
    Leaves.SteerTopLengthUpperStatement.chi1_window W L P eps epsS dev
        N1 k C cG cB cS
    K k1 j hst hchiLo hG hpre hB
  have hratio := bound_of_inAssumed_steer (hA t ht)
    (spec_chiRatioSharp_mem cS (Protocol.protocolData W.CS P N1 k) (j + 1))
  change cS.chiSharpLoA ≤ ‖Readings.zeta
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P (x t)
      (Fin.last (j + 1))‖ / steerChi1 (Protocol.protocolData W.CS P N1 k) (j + 1) ∧
    ‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P (x t)
      (Fin.last (j + 1))‖ / steerChi1 (Protocol.protocolData W.CS P N1 k) (j + 1) ≤
        cS.chiSharpHiA at hratio
  change (specZetaLenTopS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).lo' ≤
    (specZetaLenTopS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).f (x t)
  change cS.lenLoR ≤ ‖Readings.zeta
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P (x t)
    (Fin.last (j + 1))‖
  exact RecoverSFrame.zetaLen_lower_of hχ1 hratio.1 hr0 hlo hbud

end AffineCore.Leaves
