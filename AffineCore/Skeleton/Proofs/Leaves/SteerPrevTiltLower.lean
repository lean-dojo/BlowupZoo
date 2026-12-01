/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles

/-!
# Lower recovery of steer box 0: the tilt of the previous layer

We prove `SteerPrevTiltLowerStatement`, the stage-schema leaf for the lower edge of steer box 0 at
every generic stage. The box is the tilt of the previous layer, recovered in `±phiPrevR ϖ`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace SteerPrevTiltLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- The lower recovery of steer box 0 at stage `j + 1`, from the recoveries of boxes 1 and 2 and the
budget `phiTopVarpiR ϖ + (phiTopSR + vthTopHiR) s ≤ phiPrevR ϖ`: the previous tilt is the top tilt
minus the relative tilt. -/
private theorem main (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (h1 : SteerTopTiltLowerStatement) (h2 : SteerTopRelTiltUpperStatement)
    (hbud : cS.phiTopVarpiR * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1) +
        (cS.phiTopSR + cS.vthTopHiR) * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) ≤
      cS.phiPrevR * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 0 < (steerList cS pd (j + 1)).length,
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
        ((steerList cS pd (j + 1)).get ⟨0, hn⟩).lo' ≤
          ((steerList cS pd (j + 1)).get ⟨0, hn⟩).f (x t) := by
  intro pd Sset hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  have hlen := length_steerList cS pd (j + 1)
  have hn1 : 1 < (steerList cS pd (j + 1)).length := by rw [hlen]; omega
  have hn2 : 2 < (steerList cS pd (j + 1)).length := by rw [hlen]; omega
  have hT : -(cS.phiTopVarpiR * varpiAt pd (j + 1) + cS.phiTopSR * tiltScaleAt pd (j + 1)) ≤
      tiltIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) :=
    h1 _ hst hn1 hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  have hV : varthetaIdx (setupAt pd (j + 1)).P (x t) (Fin.last (j + 1)) ≤
      cS.vthTopHiR * tiltScaleAt pd (j + 1) :=
    h2 _ hst hn2 hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  change -(cS.phiPrevR * varpiAt pd (j + 1)) ≤
      tiltIdx (setupAt pd (j + 1)).P (x t) (prevIdx (j + 1))
  exact RecoverSAngles.phiPrev_lower_recoverS_of (j := j + 1) (by omega) _ (x t) hT hV (by linarith)

end SteerPrevTiltLowerStatement

open Leaves.SteerPrevTiltLowerStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the tilt of the previous layer stays at or above the lower edge of its recovered band
`±phiPrevR ϖ`. It is derived from `SteerTopTiltLowerStatement` and
`SteerTopRelTiltUpperStatement`. -/
theorem SteerPrevTiltLowerStatement.proof (h1 : SteerTopTiltLowerStatement)
    (h2 : SteerTopRelTiltUpperStatement) : SteerPrevTiltLowerStatement := by
  intro d hst
  have hbud := hst.boxFacts.steerScale.phiPrev_lo
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst h1 h2 hbud

end Leaves
end AffineCore
