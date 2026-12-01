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

/-!
# Upper recovery of steer box 1: the tilt of the top layer

We prove `SteerTopTiltUpperStatement`, the stage-schema leaf for the upper edge of steer box 1 at
every generic stage. The box is the tilt of the top layer, recovered in
`±(phiTopVarpiR ϖ + phiTopSR s)`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace SteerTopTiltUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- On a steering curve inside the assumed steer boxes, the top tilt stays between its two steer
  bounds. -/
theorem phiTopS_bounds_of_steerAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hq : 0 < cS.chiSharpLoA)
    (hbud : Real.arcsin ((max (-cB.phiTopLoR) cB.phiTopHiR *
        tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) +
        P.cLam * P.H2 * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1)) / cS.chiSharpLoA) ≤
      cS.phiTopVarpiR * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1) +
        cS.phiTopSR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 1 < (steerList cS pd (j + 1)).length,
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
        ((steerList cS pd (j + 1)).get ⟨1, hn⟩).lo' ≤
            ((steerList cS pd (j + 1)).get ⟨1, hn⟩).f (x t) ∧
          ((steerList cS pd (j + 1)).get ⟨1, hn⟩).f (x t) ≤
            ((steerList cS pd (j + 1)).get ⟨1, hn⟩).hi' := by
  intro pd Sset hn _ _ _ _ hpre hB l hl c _ x hx hx0 hA t ht
  have hΓ := hst.sched.Gam_pos
  have hL := hst.sched.logGain_pos
  have hs := hst.sched.sTilt_pos
  dsimp only [LeafData.S] at hΓ hL hs
  rw [Skeleton.ReadoutDict.readout_Gam_succ] at hΓ
  rw [Skeleton.ReadoutDict.readout_sTilt_succ] at hs
  have hB1 := hB (Sset.t1 pd.pr pd.th) ⟨hst.initBS.s_ta_le_t1, le_rfl⟩
  have h := RecoverSAngles.phiTop_recoverS_of W hst.hP N1 k (j := j + 1) (by omega) cB cS _ hΓ
    hL.le hs hq hbud hst.initBS.b_tin_le_thor hpre hB1 l hl c x hx hx0 hA t ht
  change -(cS.phiTopVarpiR * varpiAt pd (j + 1) + cS.phiTopSR * tiltScaleAt pd (j + 1)) ≤
      tiltIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) ∧
    tiltIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) ≤
      cS.phiTopVarpiR * varpiAt pd (j + 1) + cS.phiTopSR * tiltScaleAt pd (j + 1)
  exact abs_le.1 h

end SteerTopTiltUpperStatement

open Leaves.SteerTopTiltUpperStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the tilt of the top layer stays at or below the upper edge of its recovered band
`±(phiTopVarpiR ϖ + phiTopSR s)`. -/
theorem SteerTopTiltUpperStatement.proof : SteerTopTiltUpperStatement := by
  intro d hst
  have hq := hst.boxFacts.strictS.chiSharpLoA_pos
  have hbud := hst.initBS.a3_phiTop
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  exact (phiTopS_bounds_of_steerAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hq hbud
    hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht).2

end Leaves
end AffineCore
