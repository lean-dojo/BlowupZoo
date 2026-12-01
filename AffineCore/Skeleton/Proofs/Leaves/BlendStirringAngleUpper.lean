/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverPsi
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Upper recovery of blend box 9: the stirring angle `ψ`

We prove `BlendStirringAngleUpperStatement`, the stage-schema leaf for the upper edge of blend box 9
at every generic stage. The box is the stirring angle `ψ`, recovered in `(1 ± psiTolR) s*`.
`GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace BlendStirringAngleUpperStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup

/-- On a pre-field curve inside the assumed blend boxes, the angle psi stays between its two blend
  bounds. -/
theorem psiB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (htol : cB.psiTolA * sStarAt (Protocol.protocolData W.CS P N1 k) ≤ Real.pi / 2)
    (hbud : cB.phiPrevA * tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1) +
        (∑ i ∈ Finset.Ico 1 (j + 1),
          max (-cB.carried.vthOldLoA) cB.carried.vthOldHiA *
            tiltScaleAt (Protocol.protocolData W.CS P N1 k) i) ≤
      cB.psiTolR * sStarAt (Protocol.protocolData W.CS P N1 k)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 9 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        ((blendList cB pd (j + 1)).get ⟨9, hn⟩).lo' ≤
            ((blendList cB pd (j + 1)).get ⟨9, hn⟩).f (x t) ∧
          ((blendList cB pd (j + 1)).get ⟨9, hn⟩).f (x t) ≤
            ((blendList cB pd (j + 1)).get ⟨9, hn⟩).hi' := by
  intro pd Sset hn _ hGsol _ c _ x hx hx0 hA t ht
  have hs : ∀ i : ℕ, i ≤ j + 1 → 0 ≤ tiltScaleAt pd i := fun i hi ↦
    (hst.boxFacts.scales.tilt i hi).le
  obtain ⟨hnorm, hfloor, hϑ⟩ := RecoverPsi.first_layer_planting (n := j) hst.hH
    (hst.idx (j + 1) (by dsimp only; omega)).2
  have h2 : 0 < Readings.zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos (j + 1)⟩ 1 :=
    hst.cpos.zeta2Floor_pos.trans_le hfloor
  have hϑ' : Real.arcsin (Readings.ehat Sset.P Sset.x0 ⟨0, Nat.succ_pos (j + 1)⟩ 0) + Sset.x0.psi =
      sStarAt pd := by cas
  have h := RecoverPsi.psi_recoverB_of W P N1 k (j := j + 1) cB hnorm h2 hϑ' hs htol hbud
    hst.initBS.b_tin_le_thor hGsol c x hx hx0 hA t ht
  change (1 - cB.psiTolR) * sStarAt pd ≤ (x t).psi ∧ (x t).psi ≤ (1 + cB.psiTolR) * sStarAt pd
  exact h

end BlendStirringAngleUpperStatement

open Leaves.BlendStirringAngleUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the stirring angle `ψ` stays at or below the upper edge of its recovered band `(1 ± psiTolR)
s*`. -/
theorem BlendStirringAngleUpperStatement.proof : BlendStirringAngleUpperStatement := by
  intro d hst
  obtain ⟨htol, hbud⟩ := Skeleton.StageAux.RecoverPsiGlue.psi_facts_blend d hst
  dsimp only [LeafData.pd] at htol hbud
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (psiB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst htol hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end Leaves
end AffineCore
