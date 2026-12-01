/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSFrame
import AffineCore.Skeleton.Framework.ReadoutDict

/-!
# Upper recovery of steer box 4: the covector length `‖ζ‖` of the top layer

We prove `SteerTopLengthUpperStatement`, the stage-schema leaf for the upper edge of steer box 4 at
every generic stage. The box is the covector length `‖ζ‖` of the top layer, recovered in
`[lenLoR, lenHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace SteerTopLengthUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- Given recovered growth and blend runs at stage `j + 1`, the covector length `χ₁` at `t₁` is
positive and lies in `[chiLoR e^{-rhoTopDriftR}, chiHiR e^{rhoTopDriftR}]`. -/
theorem chi1_window (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hchiLo : 0 < cG.box.chiLoR) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
      (blendBoxes cB pd (j + 1)).InRecovered (Sset.preSteer pd.pr pd.th t)) →
    0 < steerChi1 pd (j + 1) ∧
    cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR) ≤ steerChi1 pd (j + 1) ∧
    steerChi1 pd (j + 1) ≤ cG.box.chiHiR * Real.exp cB.rhoTopDriftR := by
  intro pd Sset hG hpre hB
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hta_mem : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG _ hta_mem)
  obtain ⟨-, -, -, -, -, hchiG, -⟩ := hrec
  have hGam := hst.sched.Gam_pos
  dsimp only [LeafData.S] at hGam
  have hGam' : 0 < Sset.inp.Gam := by
    have := hGam
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have ht1 : Sset.ta pd.pr pd.th ≤ Sset.t1 pd.pr pd.th := by
    have h2 : Sset.t1 pd.pr pd.th = Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h2, h3]
    have : 0 < 1 / Sset.inp.Gam := one_div_pos.2 hGam'
    linarith
  have hBt1 := ((Boxes.ofList_inRecovered _ _ _).1 (hB _ ⟨ht1, le_rfl⟩)).2 _
    (spec_rhoDriftTopB_mem cB pd (j + 1))
  change -cB.rhoTopDriftR ≤
      Readings.rho Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) (Fin.last (j + 1)) -
        Readings.rho Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ∧
    Readings.rho Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) (Fin.last (j + 1)) -
        Readings.rho Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ≤ cB.rhoTopDriftR at hBt1
  have hU := (hpre.mem (Sset.t1 pd.pr pd.th) ⟨hta_mem.1.trans ht1, le_rfl⟩) (Fin.last (j + 1))
  have hχ1 : 0 < steerChi1 pd (j + 1) := lt_of_le_of_lt hst.thNonneg.len hU.2.1
  have hw := RecoverSFrame.chi1_window_of hchiLo hchiG hχ1 hBt1
  exact ⟨hχ1, hw⟩

end SteerTopLengthUpperStatement

open Leaves.SteerTopLengthUpperStatement AffineCore.Protocol AffineCore.Protocol.StageSetup
  AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the covector length `‖ζ‖` of the top layer stays at or below the upper edge of its
recovered band `[lenLoR, lenHiR]`. -/
theorem SteerTopLengthUpperStatement.proof : SteerTopLengthUpperStatement := by
  intro d hst
  have hchiLo := hst.initBS.s_chiLo_pos
  have hbud := hst.initBS.s_len_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd] at hchiLo hbud ⊢
  intro hn hG _ _ _ hpre hB l _ c _ x _ _ hA t ht
  obtain ⟨hχ1, -, hhi⟩ := chi1_window W L P eps epsS dev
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
  change (specZetaLenTopS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).f (x t) ≤
    (specZetaLenTopS cS (Protocol.protocolData W.CS P N1 k) (j + 1)).hi'
  change ‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P (x t)
    (Fin.last (j + 1))‖ ≤ cS.lenHiR
  exact RecoverSFrame.zetaLen_upper_of hχ1 (norm_nonneg _) hratio.2 hhi hbud

end AffineCore.Leaves
