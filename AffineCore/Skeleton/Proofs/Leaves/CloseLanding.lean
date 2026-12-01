/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Interface.Proofs.DeliveredFrameRelations
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.CloseLandingValues
import AffineCore.Skeleton.Framework.StageAux.CloseLandingState
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Framework.ODE.Mat2Mathlib
import AffineCore.Skeleton.Leaves.FramesUpTo
import AffineCore.Skeleton.Framework.StageAux.FrameBelow
import AffineCore.Skeleton.Framework.StageAux.StretchBelow
import AffineCore.Skeleton.Framework.StageAux.PsidotWindow
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.IndexAtTB
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.GenContinue
import CAS.CEGA
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The landing facts of a stage

We prove `CloseLandingStatement`, the close leaf that gives `CloseLanding.LandingFacts` for the
landed state at `t_b` of a generic stage: the facts about the new layer that Lemma S records at its
landing. The helpers convert the facts of Lemma S up to the planting time into frame bounds.
-/

public section

open Set AffineCore.StageAnalysis

namespace AffineCore.Leaves

namespace CloseLandingStatement

/-- From frame bounds up to stage `n`, the frame hypothesis `IsStrainFlow` of each layer
`1 ≤ j' ≤ n`. -/
private theorem frame_of_framesUpTo (d : LeafData) {n : ℕ} {T : ℝ}
    (hFr : FramesUpTo d.S d.P d.N1 d.k n T) (j' : ℕ) (hj : 1 ≤ j') (hjn : j' ≤ n) :
    IsStrainFlow (d.S.tIn j') T (d.S.Dbelow d.P d.N1 d.k j') (d.S.M j') := by
  obtain ⟨hT, hD, hM, hderiv, h0⟩ := hFr j' hj hjn
  refine ⟨hT, hD, fun t _ ↦ ?_, hM, hderiv, h0⟩
  rw [← Mat2.tr_eq_trace]
  exact Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow d.P d.N1 d.k _ j' t

/-- If the next clock is positive and `σ^2` lies in its `N^β` window, the rates `Γ` and `Λ` of the
next stage are nonnegative. -/
private theorem next_signs (d : LeafData) (hst : GenStanding d) (hσ : 0 < d.S.sigma (d.j + 1))
    (hclock : d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta ≤ d.S.sigma (d.j + 1) ^ 2 ∧
      d.S.sigma (d.j + 1) ^ 2 ≤ d.W.CSig * N d.P d.N1 (d.j + 1) ^ beta) :
    0 ≤ (Protocol.Readout.inputs d.pd (d.j + 1)).Gam ∧
      0 ≤ (Protocol.Readout.inputs d.pd (d.j + 1)).Lam := by
  have hj := hst.one_le
  have hclk : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1) := by
    refine ⟨hst.hH.sigma_zero, fun j' h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge j' (d.j + 1) with hlt | hge
    · have hc := hst.hH.clock_all j' h1 (by omega)
      rw [hst.hCdef] at hc
      exact ⟨hst.hH.sigma_pos j' hlt, hc.1, hc.2⟩
    · have : j' = d.j + 1 := by omega
      subst this
      exact ⟨hσ, hclock.1, hclock.2⟩
  obtain ⟨-, -, hS3, -⟩ := hst.hschedF (d.j + 2) hclk
  obtain ⟨hs0, hs1, -⟩ := hS3.1 (d.j + 2) (by omega) le_rfl
  have hsin : 0 ≤ Real.sin (d.S.sTilt d.P d.N1 d.k (d.j + 2)) :=
    (Real.sin_pos_of_pos_of_lt_pi hs0
      (by linarith [hst.hsmall.epss_le_half, Real.pi_gt_three])).le
  have hG : 0 ≤ d.S.Gam d.P d.N1 d.k (d.j + 1 + 1) := by
    change 0 ≤ d.S.sigma (d.j + 2 - 1) * Real.sin (d.S.sTilt d.P d.N1 d.k (d.j + 2))
    rw [show d.j + 2 - 1 = d.j + 1 from rfl]
    exact mul_nonneg hσ.le hsin
  have hL : 0 ≤ SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1 + 1) := by
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact (Skeleton.StageAux.BoxesGrowth.logGain_pos_of_standing hst (d.j + 1 + 1) (by omega)).le
  have eG : d.S.Gam d.P d.N1 d.k (d.j + 1 + 1) = (Protocol.Readout.inputs d.pd (d.j + 1)).Gam :=
    Skeleton.ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k (d.j + 1)
  have eL : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1 + 1) =
      (Protocol.Readout.inputs d.pd (d.j + 1)).Lam :=
    Skeleton.ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k (d.j + 1)
  exact ⟨eG ▸ hG, eL ▸ hL⟩

/-- In standing the readout planting times `tIn i` of the layers `1 ≤ i ≤ j` all come before
`tIn (j + 1)`, the start of the stage. -/
private theorem plantedBefore_of_standing (d : LeafData) (hst : GenStanding d) :
    PlantedBefore d.S (d.S.tIn (d.j + 1)) d.j := by
  intro i h1 h2
  have step : ∀ n : ℕ, 1 ≤ n → n < d.j + 1 → d.S.tIn n < d.S.tIn (n + 1) := fun n hn1 hn2 ↦ by
    obtain ⟨a, b, c, e⟩ := hst.hH.times n hn1 hn2
    exact (a.trans (b.trans c)).trans_eq e
  have chain : ∀ m : ℕ, i ≤ m → m ≤ d.j → d.S.tIn i < d.S.tIn (m + 1) := by
    intro m him hm
    induction m, him using Nat.le_induction with
    | base => exact step i h1 (by omega)
    | succ m _ ih => exact (ih (by omega)).trans (step (m + 1) (by omega) (by omega))
  exact chain d.j h2 le_rfl

/-- The facts of Lemma S up to the start `tIn (j + 1)` of the stage give the frame bounds of every
layer up to `j` at that time. -/
private theorem framesUpTo_of_upTo (d : LeafData) (hst : GenStanding d)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    FramesUpTo d.S d.P d.N1 d.k d.j (d.S.tIn (d.j + 1)) :=
  fun j hj hjn ↦
    (hF.loop.1 j hj (fun i h1 h2 ↦ plantedBefore_of_standing d hst i h1 (h2.trans hjn))).2.2.2.2

/-- The landing facts of the stage at its landed state at `tb`, from the close statements, the facts
of Lemma S up to the start of the stage, the stage conclusions, the time facts and the stage
index. -/
private theorem proof_of (d : LeafData) (hst : GenStanding d) (hS : CloseStatements)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((recordOf d).runData d.pd d.j))
    (hT : Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hidx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    Skeleton.StageAux.CloseLanding.LandingFacts d.C d.P d.N1 d.k d.S
      (Protocol.Readout.stageSetup d.pd d.j).P
      ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
        ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) := by
  have hj : 1 ≤ d.j := hst.one_le
  have hU := Skeleton.StageAux.CloseInstancesB.upperAt_top d hst hC hidx hS
  have hx1 : ∀ n : ℕ, 1 ≤ n → n ≤ d.j + 1 →
      Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (n - 1)) :=
    fun n _ hn ↦ Skeleton.StageAux.CloseInstances.noDefault_at d hst hC (by omega)
  have hx2 : ∀ n : ℕ, 1 ≤ n → n ≤ d.j + 1 →
      ∀ t ∈ Ico (d.S.tIn n) (d.S.tB n), Protocol.Readout.stageIndex d.pd t = n - 1 :=
    fun n h1 hn ↦ Skeleton.StageAux.CloseInstances.idx0_at d hst h1 hn
  obtain ⟨ta, tb, tc, -⟩ := hT.times_new
  have hW : d.S.tIn (d.j + 1) ≤ d.S.tB (d.j + 1) := (ta.trans (tb.trans tc)).le
  have hNβ : 0 ≤ (N d.P d.N1 (d.j + 1)) ^ beta :=
    (Real.rpow_pos_of_pos
      (Skeleton.StageAux.GenContinue.N_succ_pos d.P (one_pos.trans hst.hN1) d.j) _).le
  have hK : 0 ≤ 1 + d.L.kClock * d.epsS := by
    have := mul_nonneg hst.hL.kClock_pos.le hst.hεs.le
    linarith
  have hclock := Skeleton.StageAux.CloseLandingValues.clock_new hNβ hK hst.hsmall.clock_window
    hU.clockStep
  obtain ⟨hΓ', hΛ'⟩ := next_signs d hst hT.sigma_pos_new hclock
  have hreg :=
    Skeleton.StageAux.CloseInstancesC.regularInputs_at d hst (m := d.j + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel] at hreg
  have hpsidot := Skeleton.StageAux.PsidotWindow.psidot_continuousOn_window d hst hC hidx hreg hΓ'
    hΛ' (Skeleton.StageAux.IndexAtTB.horizon_next_nonneg d hst)
  have hlv := Skeleton.StageAux.CloseInstancesB.liveAt_top d hst hC hidx
  have hlo := Skeleton.StageAux.CloseInstances.lowerAt_top' d hst hC hS
  have hlen : d.S.tB (d.j + 1) - d.S.tIn (d.j + 1) ≤ d.W.CS / d.S.sigma (d.j + 1 - 2) := by
    have e1 : d.S.tB (d.j + 1) = (Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th :=
      Skeleton.StageAux.Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
    have e2 : d.S.tIn (d.j + 1) = (Protocol.Readout.stageSetup d.pd d.j).tin :=
      Skeleton.StageAux.Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
    have hthor : (Protocol.Readout.stageSetup d.pd d.j).thor =
        (Protocol.Readout.stageSetup d.pd d.j).tin + (Protocol.Readout.inputs d.pd d.j).horizon :=
      rfl
    have hHor : (Protocol.Readout.inputs d.pd d.j).horizon = d.W.CS / d.S.sigma (d.j - 1) := by
      change (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).horizon = _
      rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
      dsimp only [Protocol.scheduleOf]
      rw [ite_eq_right (by omega)]
      rfl
    have htb := hC.tb_le_thor
    rw [hthor, hHor] at htb
    rw [e1, e2, show d.j + 1 - 2 = d.j - 1 by omega]
    linarith
  have hsel := Skeleton.StageAux.CloseInstancesC.selectedAt_of d hst (by omega) le_rfl hlv hlo
    hU.root.2.2.2.2.2.2 hlen
  have hFrT :=
    Skeleton.StageAux.FrameBelow.framesUpTo_extend d hst hC hsel hU.root hpsidot
    (framesUpTo_of_upTo d hst hF)
  have hframe : ∀ j' : ℕ, 1 ≤ j' → j' ≤ d.j + 1 →
      IsStrainFlow (d.S.tIn j') (d.S.tB (d.j + 1)) (d.S.Dbelow d.P d.N1 d.k j') (d.S.M j') :=
    fun j' h1 h2 ↦ frame_of_framesUpTo d hFrT j' h1 h2
  have hviii := Skeleton.StageAux.CloseInstancesB.holdFrames_of_instances d hst hS (by omega)
    hlv hlo hU hx1 hx2
    (fun j' h1 h2 ↦ hframe j' h1 h2.le) (hframe (d.j + 1) (by omega) le_rfl)
    (Skeleton.StageAux.StretchBelow.stretch_at_top d hst hC hidx hS hF)
  have hz2 : d.W.zeta2Lo ≤ 1 - d.L.kZeta2 * d.epsS := hst.hsmall.chart_window.le
  have hpsi_hi : (1 + d.L.kPsi * d.epsS) * d.P.sStar ≤ d.P.psiPlus := hst.hsmall.psi_window.1
  have hpsi_lo : -d.P.psiPlus ≤ (1 - d.L.kPsi * d.epsS) * d.P.sStar := by
    have hP := hst.hP
    have hsin : 0 ≤ Real.sin d.P.sStar :=
      (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))).le
    have h0 : 0 ≤ d.P.psiPlus := by
      unfold DesignParams.psiPlus DesignParams.zPlus
      have := mul_nonneg (mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le)
        (le_trans zero_le_one hP.one_le_H2)) hsin
      linarith [hP.sStar_pos]
    have h1 : 0 ≤ (1 - d.L.kPsi * d.epsS) * d.P.sStar :=
      mul_nonneg (by linarith [hst.hsmall.psi_window.2]) hP.sStar_pos.le
    linarith
  have hpsi := Skeleton.StageAux.CloseLandingState.psi_tb d.W d.L d.P d.eps d.epsS d.N1 d.k
    hU.holdAngles hW hidx hpsi_hi hpsi_lo
  obtain ⟨hlO, hlz, hlφ⟩ := Skeleton.StageAux.CloseLandingValues.land_exact hidx hU.landingValues
  rw [hst.hCdef]
  exact
    { det_one := Skeleton.StageAux.CloseLandingState.det_one_tb d.W d.L d.P d.eps d.epsS d.N1 d.k
        hviii hW hidx
      norm_frame := Skeleton.StageAux.CloseLandingState.norm_frame_tb d.W d.L d.P d.eps d.epsS d.N1
        d.k hviii hW hidx
      zeta2_floor := Skeleton.StageAux.CloseLandingState.zeta2_floor_tb d.W d.L d.P d.eps d.epsS
        d.N1 d.k hU.holdLengths hW hidx hz2
      zeta_len := Skeleton.StageAux.CloseLandingState.zeta_len_tb d.W d.L d.P d.eps d.epsS d.N1 d.k
        hU.holdLengths hidx
      P_pos := Skeleton.StageAux.CloseLandingState.P_pos_tb d.W d.L d.P d.eps d.epsS d.N1 d.k
        hU.holdLengths hW hidx
      psi_abs := hpsi.1
      psi_window := hpsi.2
      land_zeta1 := hlz
      land_phi := hlφ
      land_Omega := hlO
      land_rho := Skeleton.StageAux.CloseLandingValues.land_rho hidx hU.landingValues
      land_gain := Skeleton.StageAux.CloseLandingValues.land_gain hidx hU.landingValues
      land_Aratio := Skeleton.StageAux.CloseLandingValues.land_Aratio hidx hU.clockStep
      clock_new := Skeleton.StageAux.CloseLandingValues.clock_new hNβ hK hst.hsmall.clock_window
        hU.clockStep
      clock_sep_new := Skeleton.StageAux.CloseLandingValues.clock_sep hU.clockStep
      vartheta_anchor_new :=
        Skeleton.StageAux.CloseLandingValues.vartheta_anchor hj hidx hU.landingValues
      Omega_anchor_new :=
        Skeleton.StageAux.CloseLandingValues.Omega_anchor hj hidx hU.landingValues }

end CloseLandingStatement

open Leaves.CloseLandingStatement in
/-- At every generic stage in standing the landing facts of the landed state hold. -/
theorem CloseLandingStatement.proof : CloseLandingStatement :=
  fun d hst hS hF hC hT _ hidx ↦ proof_of d hst hS hF hC hT hidx

end AffineCore.Leaves
