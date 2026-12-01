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
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevTiltLower

/-!
# Lower recovery of blend box 1: the tilt of the top layer

We prove `BlendTopTiltLowerStatement`, the stage-schema leaf for the lower edge of blend box 1 at
every generic stage. The box is the tilt of the top layer, recovered in
`[phiTopLoR s, phiTopHiR s]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendTopTiltLowerStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The tilt of the top layer is the tilt of the previous layer plus the relative tilt `ϑ` of the
top layer, the identity that turns the recovered bands of blend boxes 0 and 2 into the band of box
1. -/
private theorem tilt_last_eq {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1))
    (x : StageState (j + 1)) :
    tiltIdx P x (Fin.last j) = tiltIdx P x (prevIdx j) + varthetaIdx P x (Fin.last j) := by
  have h : ¬ ((Fin.last j).val = 0) := by simp only [Fin.val_last]; omega
  have hidx : (⟨(Fin.last j).val - 1, by simp only [Fin.val_last]; omega⟩ : Fin (j + 1)) =
      prevIdx j :=
    Fin.ext (by simp only [Fin.val_last]; rfl)
  unfold varthetaIdx
  rw [dite_eq_right h, hidx]
  ring

/-- On a pre-field curve inside the assumed blend boxes, the top tilt stays between its two blend
  bounds. -/
theorem phiTopB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (h2u : BlendTopRelTiltUpperStatement) (h2l : BlendTopRelTiltLowerStatement)
    (hbudLo : cB.phiTopLoR ≤ cG.box.vthTopLoR - cB.vthTopDriftR - cB.phiPrevR)
    (hbudHi : cG.box.vthTopHiR + cB.vthTopDriftR + cB.phiPrevR ≤ cB.phiTopHiR) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 1 < (blendList cB pd (j + 1)).length,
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
        ((blendList cB pd (j + 1)).get ⟨1, hn⟩).lo' ≤
            ((blendList cB pd (j + 1)).get ⟨1, hn⟩).f (x t) ∧
          ((blendList cB pd (j + 1)).get ⟨1, hn⟩).f (x t) ≤
            ((blendList cB pd (j + 1)).get ⟨1, hn⟩).hi' := by
  intro pd Sset hn hG hGsol hhit cc hcc x hx hx0 hA t ht
  have h0u' := BlendPrevTiltUpperStatement.proof _ hst
  have h0l' := BlendPrevTiltLowerStatement.proof _ hst
  have h2u' := h2u _ hst
  have h2l' := h2l _ hst
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hs0 := hst.sched.sTilt_pos
  dsimp only [LeafData.S] at hs0
  set ta : ℝ := Sset.ta pd.pr pd.th
  change cB.phiTopLoR * tiltScaleAt pd (j + 1) ≤ tiltIdx Sset.P (x t) (Fin.last (j + 1)) ∧
    tiltIdx Sset.P (x t) (Fin.last (j + 1)) ≤ cB.phiTopHiR * tiltScaleAt pd (j + 1)
  have hn0 : 0 < (blendList cB pd (j + 1)).length := lt_trans (by norm_num) hn
  have hn2 : 2 < (blendList cB pd (j + 1)).length := by
    unfold blendList; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hpu : tiltIdx Sset.P (x t) (prevIdx (j + 1)) ≤ cB.phiPrevR * tiltScaleAt pd (j + 1) :=
    h0u' hn0 hG hGsol hhit cc hcc x hx hx0 hA t ht
  have hpl : -(cB.phiPrevR * tiltScaleAt pd (j + 1)) ≤ tiltIdx Sset.P (x t) (prevIdx (j + 1)) :=
    h0l' hn0 hG hGsol hhit cc hcc x hx hx0 hA t ht
  have hvu : varthetaIdx Sset.P (x t) (Fin.last (j + 1)) ≤
      varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) +
        cB.vthTopDriftR * tiltScaleAt pd (j + 1) :=
    h2u' hn2 hG hGsol hhit cc hcc x hx hx0 hA t ht
  have hvl : varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) -
        cB.vthTopDriftR * tiltScaleAt pd (j + 1) ≤ varthetaIdx Sset.P (x t) (Fin.last (j + 1)) :=
    h2l' hn2 hG hGsol hhit cc hcc x hx hx0 hA t ht
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, -, -, hvth, -⟩ := hrec
  rw [BlendCaps.relTilt_last_eq (by omega)] at hvth
  change cG.box.vthTopLoR * tiltScaleAt pd (j + 1) ≤
      varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ∧
    varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ≤
      cG.box.vthTopHiR * tiltScaleAt pd (j + 1) at hvth
  have hs_eq : (Protocol.readout W P N1 k).sTilt P N1 k (j + 1 + 1) = tiltScaleAt pd (j + 1) :=
    Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k (j + 1)
  have hs : 0 ≤ tiltScaleAt pd (j + 1) := by rw [← hs_eq]; exact hs0.le
  have hsum := tilt_last_eq (show 1 ≤ j + 1 by omega) Sset.P (x t)
  have hbl := mul_le_mul_of_nonneg_right hbudLo hs
  have hbh := mul_le_mul_of_nonneg_right hbudHi hs
  exact ⟨by linarith [hvth.1], by linarith [hvth.2]⟩

end BlendTopTiltLowerStatement

open Leaves.BlendTopTiltLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the tilt of the top layer stays at or above the lower edge of its recovered band `[phiTopLoR
s, phiTopHiR s]`. It is derived from `BlendPrevTiltUpperStatement.proof`,
`BlendPrevTiltLowerStatement.proof`, `BlendTopRelTiltUpperStatement` and
`BlendTopRelTiltLowerStatement`. -/
theorem BlendTopTiltLowerStatement.proof (h2u : BlendTopRelTiltUpperStatement)
    (h2l : BlendTopRelTiltLowerStatement) :
    BlendTopTiltLowerStatement := by
  intro d hst
  have hbudLo := hst.initBS.b1_phiTop_lo_drift
  have hbudHi := hst.initBS.b1_phiTop_hi_drift
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (phiTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst
    h2u h2l hbudLo hbudHi hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves
