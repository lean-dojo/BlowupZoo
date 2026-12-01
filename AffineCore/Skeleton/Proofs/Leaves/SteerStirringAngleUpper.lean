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
import AffineCore.Skeleton.Framework.StageAux.RecoverPsi
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Upper recovery of steer box 12: the stirring angle `ψ`

We prove `SteerStirringAngleUpperStatement`, the stage-schema leaf for the upper edge of steer box
12 at every generic stage. The box is the stirring angle `ψ`, recovered in `(1 ± psiTolR) s*`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace SteerStirringAngleUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- On a steering curve inside the assumed steer boxes, the angle psi stays between its two steer
  bounds. -/
theorem psiS_bounds_of_steerAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (htol : cS.psiTolA * sStarAt (Protocol.protocolData W.CS P N1 k) ≤ Real.pi / 2)
    (hbud : cS.phiPrevA * varpiAt (Protocol.protocolData W.CS P N1 k) (j + 1) +
        (∑ i ∈ Finset.Ico 1 (j + 1),
          max (-cS.carried.vthOldLoA) cS.carried.vthOldHiA *
            tiltScaleAt (Protocol.protocolData W.CS P N1 k) i) ≤
      cS.psiTolR * sStarAt (Protocol.protocolData W.CS P N1 k)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 12 < (steerList cS pd (j + 1)).length,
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
        ((steerList cS pd (j + 1)).get ⟨12, hn⟩).lo' ≤
            ((steerList cS pd (j + 1)).get ⟨12, hn⟩).f (x t) ∧
          ((steerList cS pd (j + 1)).get ⟨12, hn⟩).f (x t) ≤
            ((steerList cS pd (j + 1)).get ⟨12, hn⟩).hi' := by
  intro pd Sset hn _ _ _ _ hpre _ l _ c _ x hx hx0 hA t ht
  have hΓ := hst.sched.Gam_pos
  dsimp only [LeafData.S] at hΓ
  rw [Skeleton.ReadoutDict.readout_Gam_succ] at hΓ
  have hs : ∀ i : ℕ, i ≤ j + 1 → 0 ≤ tiltScaleAt pd i := fun i hi ↦
    (hst.boxFacts.scales.tilt i hi).le
  obtain ⟨hnorm, hfloor, hϑ⟩ := RecoverPsi.first_layer_planting (n := j) hst.hH
    (hst.idx (j + 1) (by dsimp only; omega)).2
  have h2 : 0 < Readings.zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos (j + 1)⟩ 1 :=
    hst.cpos.zeta2Floor_pos.trans_le hfloor
  have hϑ' : Real.arcsin (Readings.ehat Sset.P Sset.x0 ⟨0, Nat.succ_pos (j + 1)⟩ 0) + Sset.x0.psi =
      sStarAt pd := by cas
  have h := RecoverPsi.psi_recoverS_of W P N1 k (j := j + 1) cS hnorm h2 hϑ' hs htol hbud
    hΓ hst.initBS.b_tin_le_thor hpre l c x hx hx0 hA t ht
  change (1 - cS.psiTolR) * sStarAt pd ≤ (x t).psi ∧ (x t).psi ≤ (1 + cS.psiTolR) * sStarAt pd
  exact h

end SteerStirringAngleUpperStatement

open Leaves.SteerStirringAngleUpperStatement in
/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the stirring angle `ψ` stays at or below the upper edge of its recovered band `(1 ±
psiTolR) s*`. -/
theorem SteerStirringAngleUpperStatement.proof : SteerStirringAngleUpperStatement := by
  intro d hst
  obtain ⟨htol, hbud⟩ := Skeleton.StageAux.RecoverPsiGlue.psi_facts_steer d hst
  dsimp only [LeafData.pd] at htol hbud
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht
  exact (psiS_bounds_of_steerAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst htol hbud
    hn hG hGsol hhit heq hpre hB l hl c hc x hx hx0 hA t ht).2

end Leaves
end AffineCore
