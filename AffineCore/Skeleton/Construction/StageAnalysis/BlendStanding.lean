/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1

import AffineCore.Skeleton.Framework.StageAux.BlendBridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.Stage2QuietBlend
public import AffineCore.Skeleton.Framework.StageAux.BlendTrackReadback
import AffineCore.Skeleton.Construction.StageAnalysis.BlendData
import AffineCore.Skeleton.Construction.StageAnalysis.BlendTopPair
import AffineCore.Skeleton.Proofs.Leaves.BlendTopAmplitudeLower

/-!
# Step B from the stage conclusions

We read Step B of Lemma S (`StageAnalysis.BlendStep`, the blend of stage `j + 1`) off the
conclusions of the stage schema for a datum in standing. The conclusions give the bridge inputs: the
pre-steer trajectory stays in its recovered blend boxes, every member of the kick family agrees with
it up to `t_1` and starts the blend at `blendStart`, and the times are ordered
(`bridgeInputs_of_conclusions`). From these the four parts of Step B follow: the layer below, the
drift, the tracking (`blendStep_of_slopeBand_gain`) and the steer data (`data_of_conclusions`).

`us0_window_kgyr` places the planted slope `σ_{j-1} u* / N_{j+1}` within relative `kGyr εs` of one,
which the tracking and top-pair bounds use.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendStanding

open AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Protocol.StageSetup
open AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric

/-- Bridge inputs from the stage conclusions: the pre-steer trajectory is in its recovered blend
boxes on `[t_a, t_1]`, every family member agrees with it on `[t_in, t_1]` and equals `blendStart`
at `t_a`, and `t_in ≤ t_a ≤ t_1 ≤ t_b`. -/
theorem bridgeInputs_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    (∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
      (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)) ∧
    (∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)
        (Icc (setupAt d.pd d.j).tin ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th))) ∧
    (∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      (setupAt d.pd d.j).family d.pd.pr d.pd.th l ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
        blendStart d.pd d.j) ∧
    (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th ∧
    (setupAt d.pd d.j).ta d.pd.pr d.pd.th ≤ (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ∧
    (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j := by
  obtain ⟨hta, hta1, ht1b, -, -, etB⟩ := BootBReadback.ctx_times d hst hC
  refine ⟨fun t ht ↦ ?_, fun l hl ↦ hC.family_eq_pre l hl,
    fun l hl ↦ hC.family_eq_growth l hl ⟨hta.le, le_rfl⟩, hta.le, hta1, ?_⟩
  · have h := (Boxes.toRunData_recovered _ _).1 (hC.pre_recovered t ht)
    rwa [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hst.one_le] at h
  · rw [etB]; exact ht1b

/-- Step B for every member of the kick family from the conclusions, the tracking and steer-data
parts, and, at the second stage, a flat and still first layer during the blend. -/
private theorem blendStep_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hexact2 : d.j + 1 = 2 → ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).phi (d.j + 1 - 1) t = 0 ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1 - 1) t = 0)
    (htrack : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t')
    (hdata : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      BlendData d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1)) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  obtain ⟨hpre, hfam, hfamG, hta, hta1, ht1⟩ := bridgeInputs_of_conclusions d hst hC
  intro l hl t'
  exact ⟨BlendBridge.blendPrev_of_recovered d hst hpre hfam hta ht1 hexact2 l hl t',
    BlendBridge.blendDrift_of_recovered d hst hpre hfam hfamG hta hta1 ht1 l hl t', htrack l hl t',
    hdata l hl⟩

/-- Inputs of the steer-data lemma for a member with kick `λ`: no default, agreement with the
pre-steer trajectory at `t_1`, the solution property, `blendStart ∈ U`, recovered growth at its end
and recovered blend boxes at `t_1`. -/
private theorem dataInputs_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) {lam : ℝ}
    (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax) :
    (Readout.stageSetup d.pd d.j).NoDefault d.pd.pr d.pd.th ∧
    (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ∧
    ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam) ∧
    BoxesGeneric.blendStart d.pd d.j ∈ (Readout.stageSetup d.pd d.j).U d.pd.th ∧
    (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered (BoxesGeneric.blendStart d.pd d.j) ∧
    (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) := by
  obtain ⟨hta, hta1, ht1b, htbh, -, -⟩ := BootBReadback.ctx_times d hst hC
  have htaI : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor :=
    ⟨hta.le, (hta1.trans ht1b).trans htbh⟩
  refine ⟨hC.noDefault, hC.family_eq_pre lam hl ⟨hta.le.trans hta1, le_rfl⟩,
    hC.family_solves lam hl,
    hC.growth_solves.mem _ htaI, ?_, ?_⟩
  · obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
    obtain ⟨j, rfl⟩ : ∃ j', jj = j' + 1 :=
      ⟨jj - 1, by have := hst.one_le; dsimp only at this; omega⟩
    exact (Boxes.toRunData_recovered _ _).1 (hC.growth_recovered _ htaI)
  · have h := (Boxes.toRunData_recovered _ _).1 (hC.pre_recovered _ ⟨hta1, le_rfl⟩)
    rwa [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hst.one_le] at h

/-- The steer-data part of Step B for every member of the kick family, from the conclusions, a
relative window for the planted slope and the letter inequality for `k_V0`. -/
theorem data_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    {Kus : ℝ} (hKus : 0 ≤ Kus)
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdomV :
      (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + Kus) * (1 + 2 * d.L.kChi1) ≤ 1 + d.L.kV0) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      BlendData d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) := by
  intro l hl
  obtain ⟨hND, hfam1, hsol, hUa, hrecG, hrecB⟩ := dataInputs_of_conclusions d hst hC hl
  exact BlendData.blendData_of_recovered d hst hND hl hfam1 hsol hUa hrecG
      hst.initBS.b_target_pos
    hrecB hKus hus hdomV

/-- The top pair through the blend for every member of the kick family, from the conclusions. -/
theorem topPair_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hN : 0 < N d.P d.N1 (d.j + 1)) (hσ : 0 < Readout.sigma d.pd (d.j - 1)) {Kus : ℝ}
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdom : (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) * (1 + Kus * d.epsS)
      ≤ 1 + d.L.kTopPair * d.epsS) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Theta (d.j + 1) t < 0 ∧
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1) t < 0 ∧
        |(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1) t| ≤
          (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Pamp (d.j + 1) t /
            Readout.sigma d.pd (d.j - 1) := by
  intro l hl
  obtain ⟨hpre, hfam, -, hta, _, ht1⟩ := bridgeInputs_of_conclusions d hst hC
  obtain ⟨-, -, -, -, etin, -⟩ := BootBReadback.ctx_times d hst hC
  have htimes := Bridge.stage_times_eq d.pd d.j
  have hA : Readout.tA d.pd d.j = (setupAt d.pd d.j).ta d.pd.pr d.pd.th := htimes.2.1
  have h1 : Readout.tOne d.pd d.j = (setupAt d.pd d.j).t1 d.pd.pr d.pd.th := htimes.2.2.1
  refine BlendTopPair.top_pair_of_recovered d hst (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    hst.initBS.b_target_pos ⟨?_, ?_⟩ hN hσ hus hdom
  · rw [hA, h1] at ht
    exact hfam l hl ⟨hta.trans ht.1, ht.2⟩
  · rw [hA, h1] at ht
    exact hpre t ht
  · rw [etin, hA]; exact hta
  · rw [h1]; exact ht1

/-- In standing, the inputs of the stage are regular. -/
private theorem regularInputs_sbs (d : LeafData) (hst : GenStanding d) :
    RegularInputs d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) := by
  have hN := SteerClosedFacts.N_ne_zero_of_one (P := d.P) (N1 := d.N1)
    (by change d.N1 ≠ 0; linarith [hst.hN1])
  have hsch := hst.sched
  obtain ⟨j, hj⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hsch.Gam_pos
    rw [hj] at h ⊢
    rw [ReadoutDict.readout_Gam_succ] at h; exact h
  have hΛ : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hsch.Lam_pos
    rw [hj] at h ⊢
    rw [ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k] at h; exact h
  have hbl : 0 ≤ (Readout.inputs d.pd d.j).blendLen / (Readout.inputs d.pd d.j).Gam := by
    unfold LeafData.pd at hΓ ⊢; rw [ReadoutDict.inputs_blendLen]; positivity
  exact ReadoutAlong.regularInputs_protocolData d.W hst.hP d.N1 d.k d.j hN hΓ.le hΛ.le hbl

/-- Inputs of the tracking readback: the pre-steer solution on `[t_a, t_1]` from `blendStart`, its
recovered blend boxes, recovered growth at `blendStart` with the amplitude equal to the target,
agreement of every member with it, and ordered times. -/
theorem trackInputs_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ODE.SolvesOn ((setupAt d.pd d.j).preField d.pd.pr d.pd.th) ((setupAt d.pd d.j).U d.pd.th)
        ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
        ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th) ∧
      (setupAt d.pd d.j).preSteer d.pd.pr d.pd.th ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
        blendStart d.pd d.j ∧
      (∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        (blendBoxes d.cB d.pd d.j).InRecovered ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)) ∧
      (BoxesGrowth.growthBoxes d.cG.box (setupAt d.pd d.j).P
          (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered (blendStart d.pd d.j) ∧
      Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j) = (setupAt d.pd d.j).inp.target ∧
      (∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
        EqOn ((setupAt d.pd d.j).family d.pd.pr d.pd.th l)
          ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th)
          (Icc (setupAt d.pd d.j).tin ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th))) ∧
      (setupAt d.pd d.j).tin ≤ (setupAt d.pd d.j).ta d.pd.pr d.pd.th ∧
      (setupAt d.pd d.j).t1 d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j := by
  obtain ⟨hpre, hfam, -, hta, _, ht1⟩ := bridgeInputs_of_conclusions d hst hC
  obtain ⟨-, -, -, -, hrecG, -⟩ := dataInputs_of_conclusions d hst hC
    (show (0 : ℝ) ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax from
      ⟨le_rfl, hC.lam_mem.1.le.trans hC.lam_mem.2⟩)
  have H := regularInputs_sbs d hst
  refine ⟨(RunGlue.solvesOn_preSteer H hC.noDefault).mono hta le_rfl,
    RunGlue.preSteer_eqOn_virtualGrowth H hC.noDefault ⟨hta, le_rfl⟩, hpre, ?_, hC.hit,
      hfam, hta, ht1⟩
  exact (BoxesGrowth.growthBoxes_ofStage d.cG d.pd d.j).symm ▸ hrecG

/-- Step B from the tracking and steer-data parts, the second-stage condition being supplied from
the conclusions. -/
private theorem blendStep_of_track_data (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (htrack : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t')
    (hdata : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      BlendData d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1)) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' :=
  blendStep_of_standing d hst hC (fun h2 ↦ Stage2QuietBlend.parent_quiet_blend d hst (by omega) hC)
    htrack hdata

/-- Step B for every member of the kick family from the tracking part and the hypotheses of the
steer-data part. -/
private theorem blendStep_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (htrack : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t')
    {Kus : ℝ} (hKus : 0 ≤ Kus)
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdomV :
      (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + Kus) * (1 + 2 * d.L.kChi1) ≤ 1 + d.L.kV0) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' :=
  blendStep_of_track_data d hst hC htrack (data_of_conclusions d hst hC hKus hus hdomV)

/-- In standing, the scale `σ_{j-1}` below the stage is positive. -/
theorem sigma_prev_pos_sbs (d : LeafData) (hst : GenStanding d) :
    0 < Readout.sigma d.pd (d.j - 1) := by
  obtain ⟨j, hj⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have h : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (Nat.lt_succ_self _)
  rw [hj] at h ⊢
  rw [show j + 1 - 1 = j from Nat.add_sub_cancel j 1]
  rw [show d.S.sigma (j + 1) =
      Readout.sigma d.pd j from Bridge.readout_sigma_succ d.W d.P d.N1 d.k j] at h
  exact h

/-- At the second stage (`j = 1`) the coefficients `a` and `b` of the newest layer are constant
during the blend, for every member of the kick family. -/
private theorem hS2_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    d.j = 1 → ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1)
              ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1)
              ((setupAt d.pd d.j).ta d.pd.pr d.pd.th) := by
  intro hj l hl t ht
  have htimes := Bridge.stage_times_eq d.pd d.j
  have eA : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) =
      (setupAt d.pd d.j).ta d.pd.pr d.pd.th := by
    rfl
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) =
      (setupAt d.pd d.j).t1 d.pd.pr d.pd.th := by
    rfl
  have h := Stage2QuietBlend.coef_const_blend_two d hst hj hC l hl t (by rw [eA, e1]; exact ht)
  rw [eA] at h
  exact h

/-- The planted slope `σ_{j-1} u* / N_{j+1}` is within relative `kGyr εs` of one. -/
theorem us0_window_kgyr (d : LeafData) (hst : GenStanding d) :
    (Window.relTol (d.L.kGyr * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)) := by
  have hN : 0 < N d.P d.N1 (d.j + 1) := zero_lt_one.trans_le
    (Skeleton.StageAux.ScheduleItemsS1.schedB1_N_ge d.P d.N1 hst.hN1.le (d.j + 1) (by omega)).1
  have hσ : 0 < Readout.sigma d.pd (d.j - 1) := sigma_prev_pos_sbs d hst
  have hlo := hst.us0.us0_lo
  have hhi := hst.us0.us0_hi
  simp only [LeafData.pd] at hlo hhi hσ ⊢
  have e : 4 * d.L.kGyr * d.epsS / 4 = d.L.kGyr * d.epsS := by ring
  rw [e] at hlo hhi
  constructor
  · change 1 - d.L.kGyr * d.epsS ≤ _
    rw [le_div_iff₀ hN]
    have := mul_le_mul_of_nonneg_left hlo hσ.le
    calc (1 - d.L.kGyr * d.epsS) * N d.P d.N1 (d.j + 1)
        = Readout.sigma (protocolData d.W.CS d.P d.N1 d.k) (d.j - 1) *
            ((1 - d.L.kGyr * d.epsS) * (N d.P d.N1 (d.j + 1) /
              Readout.sigma (protocolData d.W.CS d.P d.N1 d.k) (d.j - 1))) := by field_simp
      _ ≤ _ := this
  · change _ ≤ 1 + d.L.kGyr * d.epsS
    rw [div_le_iff₀ hN]
    have := mul_le_mul_of_nonneg_left hhi hσ.le
    calc _ ≤ Readout.sigma (protocolData d.W.CS d.P d.N1 d.k) (d.j - 1) *
            ((1 + d.L.kGyr * d.epsS) * (N d.P d.N1 (d.j + 1) /
              Readout.sigma (protocolData d.W.CS d.P d.N1 d.k) (d.j - 1))) := this
      _ = (1 + d.L.kGyr * d.epsS) * N d.P d.N1 (d.j + 1) := by field_simp

/-- The planted slope is within relative `2 kGyr εs` of one, the weaker form the readback uses. -/
theorem us0_window_gyr (d : LeafData) (hst : GenStanding d) :
    (Window.relTol (2 * d.L.kGyr * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)) := by
  have hg : 0 ≤ d.L.kGyr * d.epsS := mul_nonneg hst.hL.kGyr_pos.le hst.hεs.le
  obtain ⟨hlo, hhi⟩ := us0_window_kgyr d hst
  change 1 - d.L.kGyr * d.epsS ≤ _ at hlo
  change _ ≤ 1 + d.L.kGyr * d.epsS at hhi
  exact ⟨show 1 - 2 * d.L.kGyr * d.epsS ≤ _ by linarith,
    show _ ≤ 1 + 2 * d.L.kGyr * d.epsS by linarith⟩

/-- Step B for every member of the kick family from the conclusions and the tracking part. -/
private theorem blendStep_of_track (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (htrack : ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTrack d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t') :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' :=
  blendStep_of_conclusions d hst hC htrack (mul_nonneg (by norm_num) hst.hL.kGyr_pos.le)
    (us0_window_gyr d hst) hst.hDom.kV0_dom2

/-- Step B with the tracking part read back from the conclusions, given the slope band at `t_a`, the
blend gain window, the tracking letters and the sharp rate. -/
theorem blendStep_of_slopeBand_gain (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hSB : Readings.slope (blendStart d.pd d.j) (Fin.last d.j) /
        Readings.ustar d.pd.pr.eta (setupAt d.pd d.j).P ((setupAt d.pd d.j).ta d.pd.pr d.pd.th)
          (blendStart d.pd d.j) (Fin.last d.j) ∈
      Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS))
    (hGain : Real.log (Readings.Pamp ((setupAt d.pd d.j).preSteer d.pd.pr d.pd.th
          ((setupAt d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) /
        Readings.Pamp (blendStart d.pd d.j) (Fin.last d.j)) ∈
      Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS))
    (hTL : Leaves.TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j)
    (hXL : BlendTrackReadback.Letters d) (hRate : BlendTrackReadback.RateSharp d) :
    ∀ l ∈ Icc 0 (setupAt d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendStep d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  obtain ⟨hsol, hpre0, hpre, hGs, hhit, hfam, hta, ht1⟩ := trackInputs_of_conclusions d hst hC
  exact blendStep_of_track d hst hC
      (BlendTrackReadback.blendTrack_of_recovered d hst hsol hpre0 hpre
    hGs hhit hSB hfam hta ht1 (hS2_of_conclusions d hst hC) hGain hTL hXL hRate)

end AffineCore.Construction.StageAnalysis.BlendStanding
