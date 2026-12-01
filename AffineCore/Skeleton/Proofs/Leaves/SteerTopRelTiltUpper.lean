/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.PlantFacts

/-!
# Upper recovery of steer box 2: the relative tilt `ϑ` of the top layer

We prove `SteerTopRelTiltUpperStatement`, the stage-schema leaf for the upper edge of steer box 2 at
every generic stage. The box is the relative tilt `ϑ` of the top layer, recovered in
`[vthTopLoR s, vthTopHiR s]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace SteerTopRelTiltUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- At the planting of stage `j + 1` the previous covector has zero horizontal component and length
at least `lenLo`, and the new covector is the unit vector at the planting angle. -/
theorem planting (C : StageAnalysis.HypConsts) (W : StageWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (j + 2))
    (hidx : Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1) :
    Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 ⟨j, by omega⟩ 0 = 0 ∧
      C.lenLo ≤ ‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 ⟨j, by omega⟩‖ ∧
      Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
          (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 (Fin.last (j + 1)) =
        Mat2.unitAt
          (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.sAngle := by
  have htIn : (Protocol.readout W P N1 k).tIn (j + 2) =
      Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1) :=
    Bridge.readout_tIn_succ W P N1 k (j + 1)
  obtain ⟨htin, -, -, -, -, htraj, hP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (j + 1)
  have hx0 : (Readout.stageOut (Protocol.protocolData W.CS P N1 k) (j + 1)).traj
      (Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) =
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 := by
    rw [htraj, htin, Protocol.traj_tin]
  have hzeta : ∀ i : Fin (j + 2), (Protocol.readout W P N1 k).zeta (i.val + 1)
      ((Protocol.readout W P N1 k).tIn (j + 2)) =
      Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 i := by
    intro i; rw [htIn, Bridge.readout_zeta_eq W P N1 k hidx i, hx0, hP]
  refine ⟨?_, ?_, ?_⟩
  · have h := hH.land_zeta1
    rw [show j + 2 - 1 = (⟨j, by omega⟩ : Fin (j + 2)).val + 1 from rfl, hzeta] at h
    exact h
  · rw [← hzeta ⟨j, by omega⟩]
    exact (hH.zeta_len (j + 1) (by omega) (by omega)).1
  · have htop := (Protocol.setupFrom_x0_top (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).schedule
      (Protocol.advance (Readout.hist (Protocol.protocolData W.CS P N1 k) j)
        (Readout.stageOut (Protocol.protocolData W.CS P N1 k) j))).2.2.1
    rw [← Protocol.stageSetup_succ (Protocol.protocolData W.CS P N1 k) j] at htop
    exact htop

/-- On a steering curve inside the assumed steer boxes, the top-layer angle stays between its two
  steer bounds. -/
theorem varthetaTopS_bounds_of_steerAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hq : 0 < cS.chiSharpLoA)
    (hvlo : -(Real.pi / 2) ≤ cS.vthTopLoA * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hvhi : cS.vthTopHiA * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) ≤ Real.pi / 2)
    (hbudlo : cS.vthTopLoR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) ≤
      Real.arcsin (Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) *
        Real.exp (-cS.carried.rhoDriftPrevA) /
        (cS.chiSharpHiA * (cG.box.chiHiR * Real.exp cB.rhoTopDriftR))))
    (hbudhi : Real.arcsin (Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) *
        Real.exp cS.carried.rhoDriftPrevA /
        (cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)))) ≤
      cS.vthTopHiR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1))
    (hz1x : Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 ⟨j, by omega⟩ 0 = 0)
    (hlen0 : C.lenLo ≤
      ‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 ⟨j, by omega⟩‖)
    (htop : Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).x0 (Fin.last (j + 1)) =
      Mat2.unitAt (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.sAngle) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 2 < (steerList cS pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
      (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), (Boxes.ofList (blendList cB pd (j + 1))
      (blendC cB pd (j + 1))).InRecovered (Sset.preSteer pd.pr pd.th t)) →
    ∀ l ∈ Icc 0 Sset.inp.lamMax,
    ∀ c ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes cS pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c,
        ((steerList cS pd (j + 1)).get ⟨2, hn⟩).lo' ≤
            ((steerList cS pd (j + 1)).get ⟨2, hn⟩).f (x t) ∧
          ((steerList cS pd (j + 1)).get ⟨2, hn⟩).f (x t) ≤
            ((steerList cS pd (j + 1)).get ⟨2, hn⟩).hi' := by
  intro pd Sset hn hG _ _ _ hpre hB l _ c _ x hx hx0 hA t ht
  have hΓ := hst.sched.Gam_pos
  have hs := hst.sched.sTilt_pos
  have hsπ := hst.sched.sTilt_lt
  dsimp only [LeafData.S] at hΓ hs hsπ
  rw [Skeleton.ReadoutDict.readout_Gam_succ] at hΓ
  rw [Skeleton.ReadoutDict.readout_sTilt_succ] at hs hsπ
  have hB1 := hB (Sset.t1 pd.pr pd.th) ⟨hst.initBS.s_ta_le_t1, le_rfl⟩
  have hidx : (prevIdx (j + 1) : Fin (j + 1 + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp [prevIdx])
  have hz1 : Readings.zeta Sset.P Sset.x0 (prevIdx (j + 1)) 0 = 0 := by
    rw [hidx]; exact hz1x
  have hp0 : 0 < ‖Readings.zeta Sset.P Sset.x0 (prevIdx (j + 1))‖ := by
    rw [hidx]; exact hst.cpos.lenLo_pos.trans_le hlen0
  have hsle : (Readout.inputs (Protocol.protocolData W.CS P N1 k) (j + 1)).sAngle ≤ Real.pi := by
    linarith [Real.pi_pos]
  have h := RecoverSAngles.varthetaTop_recoverS_of W P N1 k (j := j + 1) (by omega) cG cB cS _ _ hΓ
    hs hsle hq hst.initBS.s_chiLo_pos hvlo hvhi hbudlo hbudhi hz1 htop hp0 hst.initBS.b_tin_le_thor
    hG hpre hB1 l c x hx hx0 hA t ht
  change cS.vthTopLoR * tiltScaleAt pd (j + 1) ≤
      varthetaIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) ∧
    varthetaIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) ≤
      cS.vthTopHiR * tiltScaleAt pd (j + 1)
  exact h

end SteerTopRelTiltUpperStatement

open Leaves.SteerTopRelTiltUpperStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the relative tilt `ϑ` of the top layer stays at or below the upper edge of its
recovered band `[vthTopLoR s, vthTopHiR s]`. -/
theorem SteerTopRelTiltUpperStatement.proof : SteerTopRelTiltUpperStatement := by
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
    hvhi hbudlo hbudhi hz1x hlen0 htop hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht).2

end Leaves
end AffineCore
