/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

/-!
# Lower recovery of blend box 7: the amplitude `-Θ` of the top layer over its target

We prove `BlendTopAmplitudeLowerStatement`, the stage-schema leaf for the lower edge of blend box 7
at every generic stage. The box is the amplitude `-Θ` of the top layer over its target, recovered in
`[pTopLoR, pTopHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

open Set

namespace AffineCore.Leaves

namespace BlendTopAmplitudeLowerStatement

open Skeleton Skeleton.StageAux Protocol

/-- At a stage `j ≥ 1` the blend boxes of `recordOf` are the generic blend boxes `blendBoxes`. -/
theorem recordOf_bBoxes_eq_bl7 (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j) :
    (recordOf d).bBoxes pd j = BoxesGeneric.blendBoxes d.cB pd j := by
  obtain ⟨ i, rfl ⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

end BlendTopAmplitudeLowerStatement

open Skeleton Skeleton.StageAux Protocol Leaves.BlendTopAmplitudeLowerStatement in
/-- On a pre-field curve inside the assumed blend boxes, the top amplitude stays between its two
blend
  bounds. -/
theorem pampTopB_bounds_of_blendAssumed : ∀ d : LeafData, GenStanding d →
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    ∀ hn : 7 < ((recordOf d).blend pd d.j).length,
    (∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (d.j + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((recordOf d).bBoxes pd d.j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        (((recordOf d).blend pd d.j).get ⟨7, hn⟩).lo' ≤
          (((recordOf d).blend pd d.j).get ⟨7, hn⟩).f (x t) ∧
          (((recordOf d).blend pd d.j).get ⟨7, hn⟩).f (x t) ≤
            (((recordOf d).blend pd d.j).get ⟨7, hn⟩).hi' := by
  intro d
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    intro hst pd Sset hn hgrow hxg hhit c hc x hx hxa hA t ht
    have hI := hst.initBS
    have hHg := hst.hitsGap
    have hG := hst.growthFacts
    have hj : 1 ≤ j := hst.one_le
    obtain ⟨ n, rfl ⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hidx := (hst.idx (n + 1) (Nat.lt_succ_self _)).2
    have hPF := InitGeneric.planting_facts_of_hypH hst.hH hidx
    have hget :
        ((recordOf ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, n + 1⟩).blend pd
          (n + 1)).get ⟨7, hn⟩ =
        BoxesGeneric.specPampTopB cB pd (n + 1) := rfl
    rw [hget]
    rw [HitsStanding.recordOf_gBoxes_of_one_le _ pd hj] at hgrow
    have hA' : ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        (BoxesGeneric.blendBoxes cB pd (n + 1)).InAssumed (x t) := by
      intro t ht; have := hA t ht; rwa [recordOf_bBoxes_eq_bl7 _ pd hj] at this
    have htf : Sset.tin + BoxesGrowth.taMaxG cG pd (n + 1) ≤ Sset.thor := hG.taMax_fit
    have ht0 : 0 ≤ BoxesGrowth.taMaxG cG pd (n + 1) := hG.taMax_nonneg
    have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor :=
      ODE.hitTime_mem (show Sset.tin ≤ Sset.thor by linarith)
    have hGta := hgrow _ hta
    have hΘx0 : Sset.x0.Theta (Fin.last (n + 1)) = Sset.inp.seed := hPF.top_Theta
    have hS0 : (BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1)).seedAmp = -Sset.inp.seed := by
      change Readings.Pamp Sset.x0 (Fin.last (n + 1)) = _
      unfold Readings.Pamp; rw [hΘx0]
    have hNP : Sset.P.Nlay (Fin.last (n + 1)) = Sset.inp.Nlay := by
      have h1 : (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P.Nlay ⟨n + 1, by omega⟩ =
          N P N1 (n + 1 + 1) :=
        ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (n + 1) (n + 1) (by omega)
      have h2 : (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay = N P N1 (n + 1 + 1) :=
        ReadoutDict.inputs_Nlay W P N1 k (n + 1)
      have h3 := InitGeneric.stageOut_P_eq (protocolData W.CS P N1 k) (n + 1)
      change (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) =
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay
      rw [← h3, h2]
      exact h1
    have hNpos : 0 < Sset.inp.Nlay := by rw [← hNP]; exact hG.nlay_pos
    have hs : 0 ≤ BoxesGeneric.tiltScaleAt pd (n + 1) := by
      have h := ReadoutDict.readout_sTilt_succ W P N1 k (n + 1)
      change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).sAngle
      rw [← h]; exact hst.sched.sTilt_pos.le
    have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
      fun τ ↦ RecoverGParentCore.eta_mem_unit hst.hP τ
    have hseed : Sset.inp.seed < 0 := hG.seed_neg
    have hslt : -Sset.inp.seed < Sset.inp.target := hG.seed_lt_target
    have hnum := hI.rb_num_pos
    have htarget : 0 < Sset.inp.target := by linarith
    have hw : ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        Readings.ramp pd.pr.eta Sset.P t (BoxesGrowth.prevIdx (n + 1)) = 1 :=
      fun t ht ↦ PlantingSlopeAt.ramp_parent_eq_one_of_le hst.hH hst.hP (hta.1.trans ht.1)
    have hS0pos : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1)).seedAmp := by
      rw [hS0]; linarith
    have hS0le : (BoxesGrowth.Frozen.ofStage cG.cap pd (n + 1)).seedAmp ≤ Sset.inp.target := by
      linarith
    exact ⟨RecoverBPampBoxes.PampTopB_lower_of_boxes cG cB pd (n + 1) hj hx hxa hhit
        hA' hGta
      (hxg.mem _ hta) hst.thNonneg.z2 hst.thNonneg.len hη hw hNpos hNP hI.rb_aPrevTolA_le_one
        hHg.chiHiR_pos hs
      hI.rb_angle_nonneg hI.rb_angle_le hI.rb_phi_le hHg.sig_pos hnum hHg.rLoR_pos
        hHg.ustar0_pos hS0pos hS0le
      hI.rb_pTopLoR_le_one t ht,
      RecoverBPampBoxes.PampTopB_upper_of_boxes cG cB pd (n + 1) hj hc hx hxa hhit htarget hA' hGta
        (hxg.mem _ hta)
      hst.thNonneg.z2 hst.thNonneg.len hη hw hNpos hNP hI.rb_aPrevTolA_le_one hHg.chiHiR_pos
        hI.s_chiLo_pos hs
      hI.rb_angle_nonneg hI.rb_angle_le hI.rb_phi_le hHg.sig_pos hnum hHg.rLoR_pos
        hHg.ustar0_pos hS0pos hS0le
      rfl rfl hI.rb_slopeMu_nonneg hI.rb_aHi_nonneg hI.rb_cap t ht⟩

/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the amplitude `-Θ` of the top layer over its target stays at or above the lower edge of its
recovered band `[pTopLoR, pTopHiR]`. -/
theorem BlendTopAmplitudeLowerStatement.proof : BlendTopAmplitudeLowerStatement := by
  intro d hst hn hgrow hxg hhit c hc x hx hxa hA t ht
  exact (pampTopB_bounds_of_blendAssumed d hst hn hgrow hxg hhit c hc x hx hxa hA t ht).1

end AffineCore.Leaves
