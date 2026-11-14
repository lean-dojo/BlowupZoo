/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.R05Rec
public import AffineCore.Skeleton.Framework.StageAux.RecoverSChiW
public import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.SteerWedgeGlue
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.StageAux.OldStrainSteer
import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactTopFrameAux
import AffineCore.Skeleton.Framework.StageAux.SteerSlopeAlong
import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

/-!
# The steer shear and covector boxes in standing

We connect `chiW_bounds` with the leaves of the stage schema. In standing, the covectors stay upward
along the run without kick and along the steer (`charts_along_preSteer`, `charts_along_steer`), the
wedge of the two newest covectors is conserved, and the inputs and clocks of the stage are those of
the schedule. A `ChiWBudget` packages the window edges `wT`, `WT`, `chiTlo`, `chiThi`, `chilod`,
`Whid` with their dominations, and `chiWBudgetOfLetterFacts` builds one from explicit formulas in
the letters (`ZhiOf`, `d2Of`, ..., `WhidOf`) once `ChiWLetterFacts` holds.

The last theorems derive, from a budget on every recovered run (`ChiWBudgetOnRecovered`), the
recovery leaves of the steer boxes number 7, 8 and 10 of the record: the covector length ratio, the
normalised shear and its sharp version.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverSChiWGlue

open Protocol Protocol.StageSetup BoxesGeneric Leaves SteerCharts SteerBoxesState OldStrainSteer

/-- In standing, along the run without kick on the blend `[ta, t1]`, every covector stays upward. -/
theorem charts_along_preSteer (d : LeafData) (hst : GenStanding d)
    (hcbG : RecoverGParent.ChartBudget d) (hcbB : BlendChartBudgetR d.cB d.pd d.j)
    (hP : GenPreSteerPath d)
    (hta : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    (ht1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th), ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t) k 1 := by
  have ⟨hG, hgsol, hpre, hpsol, hB⟩ := hP
  have hj := hst.one_le
  set S := Readout.stageSetup d.pd d.j
  set ta := S.ta d.pd.pr d.pd.th
  set t1 := S.t1 d.pd.pr d.pd.th
  have hth := hst.thNonneg
  have hx : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta S.P
      (StageField.control d.pd.pr S.P S.clock (S.frozenWith d.pd.pr d.pd.th 0 0 0)))
      (S.U d.pd.th) ta t1 (S.preSteer d.pd.pr d.pd.th) := hpsol.mono hta.1 le_rfl
  have hB' : ∀ t ∈ Icc ta t1,
      (blendBoxes d.cB d.pd d.j).InRecovered (S.preSteer d.pd.pr d.pd.th t) := by
    intro t ht
    have h := hB t ht
    rwa [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
  have h0 : ∀ k : Fin (d.j + 1), 0 < Readings.zeta S.P (S.preSteer d.pd.pr d.pd.th ta) k 1 := by
    intro k
    by_cases hk : d.j + 1 ≤ k.val + 2
    · exact hth.z2.trans_lt ((hpsol.mem ta ⟨hta.1, ht1⟩ k).2.2 hk)
    · have hkp : k ≤ prevIdx d.j := by
        simp only [Fin.le_def, prevIdx]; omega
      rw [hpre ⟨hta.1, le_rfl⟩]
      exact RecoverGParent.zeta2_pos_of d hst hcbG ⟨hgsol.mono le_rfl hta.2, ODE.flow_self,
        fun t ht ↦ RecoverGTop.gAssumed_of_gRecovered d hst (hG t ⟨ht.1, ht.2.trans hta.2⟩)⟩ k hkp
        ta ⟨hta.1, le_rfl⟩
  exact charts_persist_blend hcbB hth.len hth.det hx hB' h0

/-- In standing with the steer chart budget, along a steer run from the state at `t1` every covector
stays upward. -/
theorem charts_along_steer (d : LeafData) (hst : GenStanding d)
    (hcbS : SteerChartBudget d.cS d.pd d.j)
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    (h1 : ∀ k : Fin (d.j + 1), 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) k 1) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c, ∀ k : Fin (d.j + 1),
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k 1 := by
  have ⟨hx, h0x, hass⟩ := hR
  have hj := hst.one_le
  have hth := hst.thNonneg
  set S := Readout.stageSetup d.pd d.j
  have hx' : ODE.SolvesOn (StageField.fieldWith d.pd.pr.eta S.P
      (StageField.control d.pd.pr S.P S.clock (S.frozenAt d.pd.pr d.pd.th l))) (S.U d.pd.th)
      (S.t1 d.pd.pr d.pd.th) c x := hx
  have hass' : ∀ t ∈ Icc (S.t1 d.pd.pr d.pd.th) c, (steerBoxes d.cS d.pd d.j).InAssumed (x t) := by
    intro t ht; have h := hass t ht; rwa [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
  refine charts_persist_steer hcbS hth.len hth.det hx' hass' ?_
  intro k; rw [h0x]; exact h1 k

/-- In standing, the covector of the layer below the newest is nonzero at the planting. -/
theorem zeta_prev_x0_pos (d : LeafData) (hst : GenStanding d) :
    0 < ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j)‖ := by
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have pf := RecoverBCompactTopFrameAux.rbc_a_plantingFacts d hst
  have hC := hst.cpos.lenLo_pos
  rw [hj'] at pf ⊢
  have h := (pf.zeta_len ⟨j', by omega⟩ (by simp)).1
  exact hC.trans_le h

/-- In standing, along a steer run the wedge of the two newest covectors keeps its planted value
`sin sAngle ‖ζ_prev (x0)‖`. -/
private theorem wedge_along_steer_of_standing (d : LeafData) (hst : GenStanding d)
    (hpre : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).preField d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th))
    (htin : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
    {l c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th l)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      c x)
    (h0 : x ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      kapSt hst.one_le (Readout.stageSetup d.pd d.j).P (x t) *
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j)‖ =
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle *
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
            (prevIdx d.j)‖ := by
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have pf := RecoverBCompactTopFrameAux.rbc_a_plantingFacts d hst
  rw [hj'] at pf
  have hz1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have h := pf.land_zeta1
    rw [hj']; exact h
  have hζtop : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (Fin.last d.j) = Mat2.unitAt (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have h := pf.top_zeta
    rw [hj']; exact h
  exact SteerWedgeGlue.wedge_along_steer hst.one_le (Readout.stageSetup d.pd d.j) hst.thNonneg.det
    hst.thNonneg.z2 hpre htin hx h0 hz1 hζtop ODE.flow_self

/-- In standing, the rate of the stage is `sigma (j - 1) sin sAngle`. -/
private theorem inp_Gam_eq_of_standing (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.Gam =
      sigAt d.pd (d.j - 1) * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
  SteerWedgeGlue.inp_Gam_eq_sigma_mul_sin d.W d.P d.N1 d.k hst.one_le

/-- In standing, the steer profiles satisfy the facts used for the steer mass. -/
theorem steerProfileFacts_of_standing (d : LeafData) (hst : GenStanding d) :
    Stage1SteerMass.ProfileFacts d.pd.pr :=
  Stage1SteerMass.ProfileFacts.of_admissible hst.hP

/-- In standing, the steer profiles satisfy `Regularity.ProfileFacts`. -/
theorem profileFacts_of_standing (d : LeafData) (hst : GenStanding d) :
    Regularity.ProfileFacts d.pd.pr :=
  ReadoutAlong.profileFacts_protocolData (CS := d.W.CS) hst.hP d.N1 d.k

/-- The inputs of the stage are the readout tilt, rates and kick range of layer `d.j + 1`, with
blend length `1` and steer length `1 + 1/steerRate`. -/
private theorem inputs_of_standing (d : LeafData) :
    (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) ∧
      (Readout.stageSetup d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) ∧
      (Readout.stageSetup d.pd d.j).inp.Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) ∧
      (Readout.stageSetup d.pd d.j).inp.lamMax = d.S.lamMax d.P d.N1 d.k (d.j + 1) ∧
      (Readout.stageSetup d.pd d.j).inp.blendLen = 1 ∧
      (Readout.stageSetup d.pd d.j).inp.steerLen =
        1 + 1 / steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) := by
  refine ⟨(ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j).symm,
    (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm,
    (ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j).symm,
    (ReadoutDict.readout_lamMax_succ d.W d.P d.N1 d.k d.j).symm, ?_, ?_⟩
  · change (Readout.inputs d.pd d.j).blendLen = 1
    rw [show d.pd = protocolData d.W.CS d.P d.N1 d.k from rfl, ReadoutDict.inputs_eq_scheduleOf]
    rfl
  · change (Readout.inputs d.pd d.j).steerLen = _
    rw [show d.pd = protocolData d.W.CS d.P d.N1 d.k from rfl, ReadoutDict.inputs_eq_scheduleOf]
    rfl

/-- In standing, the stage has positive rates, `0 < sin sAngle ≤ 1`, a blend of clock length `1`
(`t1 = ta + 1/Gam`) and a steer length at least `1`. -/
theorem clocks_of_standing (d : LeafData) (hst : GenStanding d) :
    0 < (Readout.stageSetup d.pd d.j).inp.Gam ∧ 0 < (Readout.stageSetup d.pd d.j).inp.Lam ∧
      0 < (Readout.stageSetup d.pd d.j).inp.lamMax ∧
      0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle ∧
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle ≤ 1 ∧
      (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th + 1 / (Readout.stageSetup d.pd d.j).inp.Gam =
        (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ∧
      1 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen := by
  obtain ⟨hs, hG, hL, hM, hb, hst'⟩ := inputs_of_standing d
  have sc := hst.sched
  refine ⟨by rw [hG]; exact sc.Gam_pos, by rw [hL]; exact sc.Lam_pos,
    by rw [hM]; exact sc.lamMax_pos,
    ?_, Real.sin_le_one _, ?_, ?_⟩
  · rw [hs]
    exact Real.sin_pos_of_pos_of_lt_pi sc.sTilt_pos (by linarith [sc.sTilt_lt, Real.pi_pos])
  · change _ = (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th +
      (Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam
    rw [hb]
  · rw [hst']
    have hLam : 0 < steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) := by
      have h := sc.Lam_pos; unfold SkeletonReadout.Lam at h; exact h
    have : 0 ≤ 1 / steerRate d.P (d.j + 1) (logGain d.P d.N1 d.k (d.j + 1)) := by positivity
    linarith

/-- In standing, the newest covector length `chi1` at `t1` is positive. -/
theorem steerChi1_pos_of_standing (d : LeafData) (hst : GenStanding d)
    (hpre : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).preField d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th))
    (htin : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) :
    0 < steerChi1 d.pd d.j := by
  have hU := hpre.mem _ ⟨htin, le_rfl⟩ (Fin.last d.j)
  exact hst.thNonneg.len.trans_lt hU.2.1

/-- In standing, the hit time lies between the planting time and the horizon end. -/
theorem ta_mem_of_standing (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor := by
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) :=
    hst.hH.sigma_pos (d.j - 1) (by omega)
  have hCS : 0 < d.W.CS := by linarith [hst.hW.CS_gt]
  have hhor : 0 ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    change 0 ≤ (Readout.inputs d.pd d.j).horizon
    rw [show d.pd = protocolData d.W.CS d.P d.N1 d.k from rfl, ReadoutDict.inputs_eq_scheduleOf]
    change 0 ≤ (if d.j + 1 ≤ 1 then _ else _)
    rw [ite_eq_right (by omega)]
    exact div_nonneg hCS.le hσ.le
  have hh : (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).thor := by
    change (Readout.stageSetup d.pd d.j).tin ≤
      (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon
    linarith
  exact ODE.hitTime_mem hh

/-- In standing with the chart budgets and the dominations, along a steer run the normalised shear
and the newest covector length stay in their windows. -/
private theorem chiW_bounds_of_standing (d : LeafData) (hst : GenStanding d)
    (hcbG : RecoverGParent.ChartBudget d) (hcbB : BlendChartBudgetR d.cB d.pd d.j)
    (hcbS : SteerChartBudget d.cS d.pd d.j) (hθ : thetaA d.cS d.pd d.j ≤ Real.pi / 2)
    (haA : d.cS.carried.aPrevTolA ≤ 1) (hlo : 0 < d.cS.chiRatLoA) (hvtop : 0 ≤ d.cS.vthTopLoA)
    (hta : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    (hP : GenPreSteerPath d) {l c : ℝ} (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x)
    {a₁ wT WT χTlo χThi χlod Whid : ℝ}
    (hz1 : |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th /
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - 1| ≤ a₁) (ha₁ : 0 ≤ a₁)
    (hdom : RecoverSChiW.Dominations d.cS d.pd d.j
      (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)
      l (E2hiSt d.cS d.pd d.j)
      (max |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th|
        (|l| * |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2))
      a₁ d.cB.omPrevR wT WT χTlo χThi χlod Whid) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      -wT ≤ (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1) ∧
      χlod ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
      (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1) ≤ Whid ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤
        χThi + ((1 + dC1 d.cS d.pd d.j) * Whid +
          d.cS.chiRatHiA * steerChi1 d.pd d.j * E2hiSt d.cS d.pd d.j /
            (Readout.stageSetup d.pd d.j).inp.Gam) *
          ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) := by
  have ⟨hx, h0x, hass⟩ := hR
  have ⟨_, _, _, hpsol, hB⟩ := hP
  have hj := hst.one_le
  have hth := hst.thNonneg
  obtain ⟨hΓ, hΛ', hlamMax, hκ₀', hκ₀le, hblendEq, hsl'⟩ := clocks_of_standing d hst
  have hpr := profileFacts_of_standing d hst
  have hpf' := steerProfileFacts_of_standing d hst
  set S := Readout.stageSetup d.pd d.j
  have htin : S.tin ≤ S.t1 d.pd.pr d.pd.th := by
    have : 0 ≤ 1 / S.inp.Gam := by positivity
    linarith [hta.1, hblendEq]
  have hta1 : S.ta d.pd.pr d.pd.th ≤ S.t1 d.pd.pr d.pd.th := by
    have : 0 ≤ 1 / S.inp.Gam := by positivity
    linarith [hblendEq]
  have hχ₁ := steerChi1_pos_of_standing d hst hpsol htin
  have hpreC := charts_along_preSteer d hst hcbG hcbB hP hta hta1
  have h1 := hpreC (S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩
  have hC := charts_along_steer d hst hcbS hR h1
  have hIn : ∀ t ∈ Icc (S.t1 d.pd.pr d.pd.th) c, (steerBoxes d.cS d.pd d.j).InAssumed (x t) := by
    intro t ht; have h := hass t ht; rwa [SteerSlopeAlong.recordOf_sBoxes_pos d d.pd hj] at h
  have hE2 : ∀ t ∈ Icc (S.t1 d.pd.pr d.pd.th) c,
      |SteerAlong.oldE2 d.pd.pr.eta S.P t (x t)| ≤ E2hiSt d.cS d.pd d.j := by
    intro t ht
    refine OldStrainSteer.abs_oldE2_le hj (hIn t ht) d.pd.pr.eta t
      (fun k _ ↦ hC t ht k) (hC t ht (Fin.last d.j)) ?_ hcbS.vthOldLo_nonneg hvtop
      hcbS.scale_nonneg
    intro k _
    obtain ⟨h0, h1⟩ :=
      hpf'.eta_range ((setupAt d.pd d.j).P.Gam k * (t - (setupAt d.pd d.j).P.tin k))
    change |d.pd.pr.eta ((setupAt d.pd d.j).P.Gam k * (t - (setupAt d.pd d.j).P.tin k))| ≤ 1
    rw [abs_of_nonneg h0]; exact h1
  have hH2 : ∀ y : ℝ, |d.pd.pr.eta2 y| ≤ d.P.H2 := fun y ↦ hst.hP.eta2_bound y
  have hZ := RecoverSChiW.abs_zeta1_le_along (Sset := S) hpf' hpr hth.z2 hΓ hΛ' (le_of_eq hblendEq)
    hH2 hx h0x
  have hWa : |(x (S.t1 d.pd.pr d.pd.th)).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1)| ≤
      d.cB.omPrevR := by
    rw [h0x]
    have h := hB (S.t1 d.pd.pr d.pd.th) ⟨hta1, le_rfl⟩
    rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at h
    exact RecoverSChiW.entry_W_abs_le h (TrackLettersOfStanding.sigAt_prev_pos d hst)
  exact RecoverSChiW.chiW_bounds d.cS d.pd hj hpf' hpr hth.z2 hth.len hΓ hΛ'
    (le_of_eq hblendEq)
    hsl' (TrackLettersOfStanding.sigAt_prev_pos d hst) hκ₀' (inp_Gam_eq_of_standing d hst) hχ₁ hl.1
      hc.1 hc.2 hx h0x hIn
    (zeta_prev_x0_pos d hst) (wedge_along_steer_of_standing d hst hpsol htin hx h0x)
    (fun t ht ↦ hC t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ RecoverGParent.ramp_prev_eq_one_of d hst (htin.trans ht.1))
    hE2 hZ hz1 ha₁ hθ haA hlo hWa hdom

section LetterFacts

/-- The bound `max |z1| (lamMax chi1 H2)` on the horizontal component of the newest covector during
the steer. -/
@[expose] def ZhiOf (d : LeafData) : ℝ :=
  max |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th|
    (|(Readout.stageSetup d.pd d.j).inp.lamMax| *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2)

/-- The tolerance `δ₂` of the shear equation M2, as a function of the horizontal bound. -/
@[expose] def d2Of (d : LeafData) (Zhi : ℝ) : ℝ :=
  (1 + d.cS.carried.aPrevTolA) * (Zhi * (thetaA d.cS d.pd d.j ^ 2 / 2) +
    (1 + dKap d.cS) * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle *
      ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j) ^ 2 / 2)) /
    (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle * (d.cS.chiRatLoA * steerChi1 d.pd d.j))

/-- The tolerance `δ₃` of the shear equation M2. -/
@[expose] def d3Of (d : LeafData) (a₁ : ℝ) : ℝ := a₁ + dC3 d.cS + a₁ * dC3 d.cS

/-- The tolerance `δ₁` of the covector length equation M1. -/
@[expose] def d1Of (d : LeafData) : ℝ :=
  d.cS.chiRatHiA * steerChi1 d.pd d.j * E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam

/-- The lower shear window `wT` at the end of the ramp. -/
@[expose] def wTOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  d.cB.omPrevR + ((1 + dC2 d.cS) * d3Of d a₁ / (d.cS.chiRatLoA * steerChi1 d.pd d.j) +
    d2Of d (ZhiOf d)) * 1

/-- The lower covector length window at the end of the ramp. -/
@[expose] def chiTloOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  steerChi1 d.pd d.j - ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) * 1

/-- The upper shear window at the end of the ramp. -/
@[expose] def WTOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  d.cB.omPrevR + ((1 + dC2 d.cS) * (1 + d3Of d a₁) / chiTloOf d a₁ + d2Of d (ZhiOf d)) * 1

/-- The upper covector length window at the end of the ramp. -/
@[expose] def chiThiOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  steerChi1 d.pd d.j + ((1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d) * 1 +
    (1 + dC1 d.cS d.pd d.j) * ((1 + dC2 d.cS) * (1 + d3Of d a₁) / chiTloOf d a₁ +
      d2Of d (ZhiOf d)) * 1 ^ 2 / 2

/-- The lower covector length window over the dip. -/
@[expose] def chilodOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  chiTloOf d a₁ - ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) *
    ((Readout.stageSetup d.pd d.j).inp.steerLen - 1)

/-- The upper shear window over the dip. -/
@[expose] def WhidOf (d : LeafData) (a₁ : ℝ) : ℝ :=
  WTOf d a₁ + ((1 + dC2 d.cS) / chilodOf d a₁ + d2Of d (ZhiOf d)) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) +
    (1 + dC2 d.cS) * (1 + dC3 d.cS) *
        ((Readout.stageSetup d.pd d.j).inp.lamMax /
          ((Readout.stageSetup d.pd d.j).inp.Lam *
            Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) *
        steerChi1 d.pd d.j / chilodOf d a₁ * 1

/-- The inequalities on the letter formulas that make them a valid `ChiWBudget`: sign facts, the
deviation of `z1`, the domination of `δ₂`, positive length windows, and windows inside the recovered
bands of the steer boxes. -/
structure ChiWLetterFacts (d : LeafData) (a₁ : ℝ) : Prop where
  /-- The allowance for the relative horizontal-covector error is nonnegative. -/
  a1_nonneg : 0 ≤ a₁
  /-- The relative error `z1/sin(sAngle)-1` has absolute value at most `a₁`. -/
  z1_dev : |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th /
    Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - 1| ≤ a₁
  /-- The assumed previous-layer gradient-ratio tolerance is nonnegative. -/
  aPrevTolA_nonneg : 0 ≤ d.cS.carried.aPrevTolA
  /-- The assumed previous-layer gradient-ratio tolerance is at most one. -/
  aPrevTolA_le : d.cS.carried.aPrevTolA ≤ 1
  /-- The model coefficient `d2Of d (ZhiOf d)` is at most `c2Lo` divided by the assumed length
  ceiling. -/
  rel : d2Of d (ZhiOf d) ≤ c2Lo d.cS / (d.cS.chiRatHiA * steerChi1 d.pd d.j)
  /-- The explicit ramp-end covector-length floor is positive. -/
  chiTlo_pos : 0 < chiTloOf d a₁
  /-- The explicit covector-length floor over the dip is positive. -/
  chilod_pos : 0 < chilodOf d a₁
  /-- The recovered lower normalized-shear edge lies below the explicit model floor `-wTOf`. -/
  wLoR_le : d.cS.wLoR ≤ -wTOf d a₁
  /-- The sharp recovered lower normalized-shear edge lies below the explicit model floor
  `-wTOf`. -/
  wSharpLoR_le : d.cS.wSharpLoR ≤ -wTOf d a₁
  /-- The explicit upper shear bound over the dip lies below the recovered ceiling. -/
  Whid_le_wHiR : WhidOf d a₁ ≤ d.cS.wHiR
  /-- The explicit dip length floor exceeds the recovered ratio floor times the initial length. -/
  chiRatLoR_le : d.cS.chiRatLoR * steerChi1 d.pd d.j ≤ chilodOf d a₁
  /-- The explicit dip length floor exceeds the sharp recovered ratio floor times the initial
  length. -/
  chiSharpLoR_le : d.cS.chiSharpLoR * steerChi1 d.pd d.j ≤ chilodOf d a₁
  /-- The explicit ramp-end length ceiling plus the remaining steer drift fits in the recovered
  ratio ceiling. -/
  chiThi_le_chiRatHiR : chiThiOf d a₁ + ((1 + dC1 d.cS d.pd d.j) * WhidOf d a₁ + d1Of d) *
    ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiRatHiR * steerChi1 d.pd d.j
  /-- The explicit ramp-end length ceiling plus the remaining steer drift fits in the sharp
  recovered ratio ceiling. -/
  chiThi_le_chiSharpHiR : chiThiOf d a₁ + ((1 + dC1 d.cS d.pd d.j) * WhidOf d a₁ + d1Of d) *
    ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiSharpHiR * steerChi1 d.pd d.j

end LetterFacts

/-- A budget for the steer shear and covector boxes: the window edges, the chart budgets of the
three phases, and the dominations and inclusions that `chiW_bounds` needs. -/
structure ChiWBudget (d : LeafData) where
  /-- The deviation of `z1 / sin sAngle` from `1`. -/
  a1 : ℝ
  /-- The lower shear window. -/
  wT : ℝ
  /-- The upper shear window at the end of the ramp. -/
  WT : ℝ
  /-- The lower covector length window at the end of the ramp. -/
  chiTlo : ℝ
  /-- The upper covector length window at the end of the ramp. -/
  chiThi : ℝ
  /-- The lower covector length window over the dip. -/
  chilod : ℝ
  /-- The upper shear window over the dip. -/
  Whid : ℝ
  /-- The growth tilt bounds keep all charts through the previous layer below `π/2`. -/
  chartG : RecoverGParent.ChartBudget d
  /-- The recovered blend bands keep the covectors inside their upward charts. -/
  chartB : BlendChartBudgetR d.cB d.pd d.j
  /-- The assumed steer bands keep the covectors inside their upward charts. -/
  chartS : SteerChartBudget d.cS d.pd d.j
  /-- The assumed top-to-previous angle bound is at most `π/2`. -/
  thetaA_le : thetaA d.cS d.pd d.j ≤ Real.pi / 2
  /-- The assumed previous-layer gradient-ratio tolerance is at most one. -/
  aPrevTolA_le : d.cS.carried.aPrevTolA ≤ 1
  /-- The assumed lower covector-length ratio is positive. -/
  chiRatLoA_pos : 0 < d.cS.chiRatLoA
  /-- The assumed lower top relative-tilt coefficient is nonnegative. -/
  vthTopLoA_nonneg : 0 ≤ d.cS.vthTopLoA
  /-- The allowance for the relative horizontal-covector error is nonnegative. -/
  a1_nonneg : 0 ≤ a1
  /-- The relative error `z1/sin(sAngle)-1` has absolute value at most `a1`. -/
  z1_dev : |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th /
    Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - 1| ≤ a1
  /-- For every kick in `[0,lamMax]`, the model domination inequalities hold with these ramp and
  dip windows. -/
  dom : ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax,
    RecoverSChiW.Dominations d.cS d.pd d.j (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) l
      (E2hiSt d.cS d.pd d.j)
      (max |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th|
        (|l| * |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2))
      a1 d.cB.omPrevR wT WT chiTlo chiThi chilod Whid

  /-- The recovered lower normalized-shear edge lies below the model floor `-wT`. -/
  wLoR_le : d.cS.wLoR ≤ -wT
  /-- The sharp recovered lower normalized-shear edge lies below the model floor `-wT`. -/
  wSharpLoR_le : d.cS.wSharpLoR ≤ -wT
  /-- The model upper shear bound over the dip lies below the recovered ceiling. -/
  Whid_le_wHiR : Whid ≤ d.cS.wHiR
  /-- The model length floor over the dip exceeds the recovered ratio floor times the initial
  length. -/
  chiRatLoR_le : d.cS.chiRatLoR * steerChi1 d.pd d.j ≤ chilod
  /-- The model length floor over the dip exceeds the sharp recovered ratio floor times the
  initial length. -/
  chiSharpLoR_le : d.cS.chiSharpLoR * steerChi1 d.pd d.j ≤ chilod
  /-- The ramp-end length ceiling plus the remaining steer drift fits in the recovered ratio
  ceiling. -/
  chiThi_le_chiRatHiR : chiThi + ((1 + dC1 d.cS d.pd d.j) * Whid +
      d.cS.chiRatHiA * steerChi1 d.pd d.j * E2hiSt d.cS d.pd d.j /
        (Readout.stageSetup d.pd d.j).inp.Gam) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiRatHiR * steerChi1 d.pd d.j
  /-- The ramp-end length ceiling plus the remaining steer drift fits in the sharp recovered
  ratio ceiling. -/
  chiThi_le_chiSharpHiR : chiThi + ((1 + dC1 d.cS d.pd d.j) * Whid +
      d.cS.chiRatHiA * steerChi1 d.pd d.j * E2hiSt d.cS d.pd d.j /
        (Readout.stageSetup d.pd d.j).inp.Gam) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiSharpHiR * steerChi1 d.pd d.j

/-- With a budget, along a steer run with kick `l ∈ [0, lamMax]` the normalised shear and the newest
covector length stay in the budget windows. -/
private theorem chiW_bounds_of_budget (d : LeafData) (hst : GenStanding d) (B : ChiWBudget d)
    (hP : GenPreSteerPath d) {l c : ℝ} (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hc : c ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
    {x : ℝ → StageState (d.j + 1)} (hR : GenSteerRun d l c x) :
    ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
      -B.wT ≤ (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1) ∧
      B.chilod ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
      (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1) ≤ B.Whid ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤
        B.chiThi + ((1 + dC1 d.cS d.pd d.j) * B.Whid +
          d.cS.chiRatHiA * steerChi1 d.pd d.j * E2hiSt d.cS d.pd d.j /
            (Readout.stageSetup d.pd d.j).inp.Gam) *
          ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) :=
  chiW_bounds_of_standing d hst B.chartG B.chartB B.chartS B.thetaA_le B.aPrevTolA_le
    B.chiRatLoA_pos B.vthTopLoA_nonneg (ta_mem_of_standing d hst) hP hl hc hR B.z1_dev
    B.a1_nonneg (B.dom l hl)

/-- `1 + dKap > 0`. -/
private theorem one_add_dKap_pos (c : SteerBoxConsts) : 0 < 1 + dKap c := by
  unfold dKap; have := Real.exp_pos c.carried.rhoDriftPrevA; linarith

/-- `1 + dC1 > 0`. -/
private theorem one_add_dC1_pos (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    0 < 1 + dC1 c pd j := by
  have h : 1 + dC1 c pd j = (1 + dKap c) * (1 + thetaA c pd j ^ 2 / 2) := by unfold dC1; ring
  rw [h]; exact mul_pos (one_add_dKap_pos c) (by positivity)

/-- `1 + dC2 ≥ 0` when `aPrevTolA ≥ 0`. -/
private theorem one_add_dC2_nonneg {c : SteerBoxConsts} (ha : 0 ≤ c.carried.aPrevTolA) :
    0 ≤ 1 + dC2 c := by
  have h : 1 + dC2 c = (1 + c.carried.aPrevTolA) * (1 + dKap c) := by unfold dC2; ring
  rw [h]; exact mul_nonneg (by linarith) (one_add_dKap_pos c).le

/-- `1 + dC3 > 0`. -/
private theorem one_add_dC3_pos (c : SteerBoxConsts) : 0 < 1 + dC3 c := by
  unfold dC3; exact one_add_dKap_pos c

/-- `d2Of` is monotone in the horizontal bound. -/
private theorem d2Of_mono (d : LeafData) (ha : 0 ≤ d.cS.carried.aPrevTolA)
    (hκ₀ : 0 ≤ Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) (hlo : 0 ≤ d.cS.chiRatLoA)
    {Z Z' : ℝ} (hZ : Z ≤ Z') : d2Of d Z ≤ d2Of d Z' := by
  unfold d2Of
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hκ₀ (mul_nonneg hlo (norm_nonneg _)))
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have : Z * (thetaA d.cS d.pd d.j ^ 2 / 2) ≤ Z' * (thetaA d.cS d.pd d.j ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hZ (by positivity)
  linarith

/-- For a kick in `[0, lamMax]`, the horizontal bound `max |z1| (|l| |chi1| H2)` is at most
`ZhiOf`. -/
private theorem Zhi_le_ZhiOf (d : LeafData) {l : ℝ}
    (hl : l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hH2 : 0 ≤ d.P.H2) :
    max |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th|
        (|l| * |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) ≤ ZhiOf d := by
  unfold ZhiOf
  refine max_le_max le_rfl ?_
  have hl' : |l| ≤ |(Readout.stageSetup d.pd d.j).inp.lamMax| := by grind
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (abs_nonneg _)) hH2

/-- The budget built from the letter formulas, given `ChiWLetterFacts`. -/
noncomputable def chiWBudgetOfLetterFacts (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (F : ChiWLetterFacts d a₁) : ChiWBudget d := by
  have hj := hst.one_le
  have hC := hst.hCdef
  have hS : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS := hst.hcSeq
  have hG := hst.hcGeq
  have hvLoA : d.cG.box.vthOldLoA = d.W.cvth / 2 := by rw [hG]; rfl
  have hvA : d.cG.box.vthOldHiA = 2 * d.W.Cvth := by rw [hG]; rfl
  have hpA : d.cG.box.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hG]; rfl
  obtain ⟨hΓ, hΛ, hlamMax, hκ₀, hκ₀le, hblendEq, hsl⟩ := clocks_of_standing d hst
  have hlo : 0 < d.cS.chiRatLoA := by rw [hS]; change (0 : ℝ) < 1 / 2; norm_num
  have hH2 : 0 ≤ d.P.H2 := le_trans zero_le_one hst.hP.one_le_H2
  have hθ : thetaA d.cS d.pd d.j ≤ Real.pi / 2 := by
    obtain ⟨_, _, hS3, _, _⟩ := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hC)
    dsimp only [LeafData.S] at hS3
    have hS3j := hS3.1 (d.j + 1) (by omega) le_rfl
    have hsq := hS3j.2.2.2.2.2.1
    have hsEq : tiltScaleAt d.pd d.j =
        tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := by
      change Readout.tiltS d.pd d.j = _; exact BoxesGrowth.tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j
    have hspos : 0 ≤ tiltScaleAt d.pd d.j :=
      (ChartBudgetsOfStanding.steerChartBudget_of_standing d hst).scale_nonneg d.j le_rfl
    unfold thetaA
    have hlo1 : |d.cS.vthTopLoA| ≤ 1 := by
      rw [hS]; simp only [SteerBoxConsts.ofLetters]; norm_num
    have hhi : |d.cS.vthTopHiA| = 2 * d.W.Cvth := by
      rw [hS]; simp only [SteerBoxConsts.ofLetters]
      exact abs_of_pos (by linarith [hst.hW.Cvth_gt])
    rw [hhi, abs_of_nonneg hspos, hsEq]
    rw [hsEq] at hspos
    have hεs := hst.hεs
    have hs1 := hst.hP.sStar_lt_one
    have hs0 := hst.hP.sStar_pos
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hhalf : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
    have hsle := hS3j.2.1
    have h1 : (|d.cS.vthTopLoA| + 2 * d.W.Cvth) *
        tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) ≤
        1 * tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) +
        2 * d.W.Cvth * tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma
          (d.j + 1) := by
      nlinarith
    nlinarith
  refine
    { a1 := a₁, wT := wTOf d a₁, WT := WTOf d a₁, chiTlo := chiTloOf d a₁, chiThi := chiThiOf d a₁,
      chilod := chilodOf d a₁, Whid := WhidOf d a₁,
      chartG := RecoverGTop.chartBudget_ofLetters d hst hvLoA hvA hpA hC,
      chartB := ChartBudgetsOfStanding.blendChartBudgetR_of_standing d hst, chartS :=
        ChartBudgetsOfStanding.steerChartBudget_of_standing d hst,
      thetaA_le := hθ, aPrevTolA_le := F.aPrevTolA_le, chiRatLoA_pos := hlo,
      vthTopLoA_nonneg := by rw [hS]; simp only [SteerBoxConsts.ofLetters]; norm_num,
      a1_nonneg := F.a1_nonneg, z1_dev := F.z1_dev, dom := ?_,
      wLoR_le := F.wLoR_le, wSharpLoR_le := F.wSharpLoR_le, Whid_le_wHiR := F.Whid_le_wHiR,
      chiRatLoR_le := F.chiRatLoR_le, chiSharpLoR_le := F.chiSharpLoR_le,
      chiThi_le_chiRatHiR := F.chiThi_le_chiRatHiR,
      chiThi_le_chiSharpHiR := F.chiThi_le_chiSharpHiR }
  intro l hl
  have hZ := Zhi_le_ZhiOf d hl hH2
  have hd2 := d2Of_mono d F.aPrevTolA_nonneg hκ₀.le hlo.le hZ
  have hC1 := one_add_dC1_pos d.cS d.pd d.j
  have hC2 := one_add_dC2_nonneg F.aPrevTolA_nonneg
  have hC3 := one_add_dC3_pos d.cS
  have hχ₁0 : 0 ≤ steerChi1 d.pd d.j := norm_nonneg _
  have hℓ : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, F.chiTlo_pos, ?_, F.chilod_pos, ?_, ?_⟩
  · exact hd2.trans F.rel
  · change d.cB.omPrevR + ((1 + dC2 d.cS) * (a₁ + dC3 d.cS + a₁ * dC3 d.cS) /
        (d.cS.chiRatLoA * steerChi1 d.pd d.j) + d2Of d _) * 1 ≤ wTOf d a₁
    unfold wTOf d3Of; linarith
  · change d.cB.omPrevR + ((1 + dC2 d.cS) * (1 + (a₁ + dC3 d.cS + a₁ * dC3 d.cS)) / chiTloOf d a₁ +
        d2Of d _) * 1 ≤ WTOf d a₁
    unfold WTOf d3Of; linarith
  · change chiTloOf d a₁ ≤ steerChi1 d.pd d.j -
      ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) * 1
    unfold chiTloOf; exact le_rfl
  · change steerChi1 d.pd d.j + ((1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d) * 1 +
        (1 + dC1 d.cS d.pd d.j) * ((1 + dC2 d.cS) * (1 + (a₁ + dC3 d.cS + a₁ * dC3 d.cS)) /
          chiTloOf d a₁ + d2Of d _) * 1 ^ 2 / 2 ≤ chiThiOf d a₁
    unfold chiThiOf d3Of
    have := mul_le_mul_of_nonneg_left hd2 hC1.le
    nlinarith
  · change chilodOf d a₁ ≤ chiTloOf d a₁ - ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1)
    unfold chilodOf; exact le_rfl
  · change WTOf d a₁ + ((1 + dC2 d.cS) / chilodOf d a₁ + d2Of d _) *
        ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) +
        (1 + dC2 d.cS) * (1 + dC3 d.cS) * (l / ((Readout.stageSetup d.pd d.j).inp.Lam *
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) * steerChi1 d.pd d.j /
          chilodOf d a₁ * 1 ≤ WhidOf d a₁
    unfold WhidOf
    have h1 := mul_le_mul_of_nonneg_right hd2 hℓ
    have hc : l / ((Readout.stageSetup d.pd d.j).inp.Lam *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) ≤
        (Readout.stageSetup d.pd d.j).inp.lamMax / ((Readout.stageSetup d.pd d.j).inp.Lam *
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
      div_le_div_of_nonneg_right hl.2 (by positivity)
    have hab : 0 ≤ (1 + dC2 d.cS) * (1 + dC3 d.cS) := mul_nonneg hC2 hC3.le
    have h2 : (1 + dC2 d.cS) * (1 + dC3 d.cS) * (l / ((Readout.stageSetup d.pd d.j).inp.Lam *
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) * steerChi1 d.pd d.j /
          chilodOf d a₁ * 1 ≤
        (1 + dC2 d.cS) * (1 + dC3 d.cS) * ((Readout.stageSetup d.pd d.j).inp.lamMax /
          ((Readout.stageSetup d.pd d.j).inp.Lam *
            Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle)) * steerChi1 d.pd d.j /
          chilodOf d a₁ * 1 := by
      rw [mul_one, mul_one]
      refine div_le_div_of_nonneg_right ?_ F.chilod_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hab) hχ₁0
    linarith

/-- Entry 7 of the steer list of the record is the covector length ratio box. -/
private theorem recordOf_steer_get7 (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hn : 7 < ((recordOf d).steer pd j).length) :
    ((recordOf d).steer pd j).get ⟨7, hn⟩ = specChiRatio d.cS pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Entry 8 of the steer list of the record is the normalised shear box. -/
private theorem recordOf_steer_get8 (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hn : 8 < ((recordOf d).steer pd j).length) :
    ((recordOf d).steer pd j).get ⟨8, hn⟩ = specWnorm d.cS pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Entry 10 of the steer list of the record is the sharp normalised shear box. -/
private theorem recordOf_steer_get10 (d : LeafData) (pd : ProtocolData) {j : ℕ} (hj : 1 ≤ j)
    (hn : 10 < ((recordOf d).steer pd j).length) :
    ((recordOf d).steer pd j).get ⟨10, hn⟩ = specWnormSharp d.cS pd j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- A chi and W budget for every standing leaf whose growth and blend boxes recover along the
growth and pre-steer paths. -/
@[expose] def ChiWBudgetOnRecovered : Type :=
  ∀ d : LeafData, GenStanding d → GenPreSteerPath d →
    (Readout.stageSetup d.pd d.j).growthAmp d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) =
          (Readout.stageSetup d.pd d.j).inp.target →
    ChiWBudget d

/-- The lower recovery leaf of steer box 8 from budgets on the recovered runs. -/
theorem steerPrevNormVorticityLowerStatement_of_budget (B : ChiWBudgetOnRecovered) :
    SteerPrevNormVorticityLowerStatement := by
  intro d hst hn hG hgsol hhit hpre hpsol hB l hl c hc x hx h0x hass t ht
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have B' := B d hst hP hhit
  have h := chiW_bounds_of_budget d hst B' hP hl hc ⟨hx, h0x, hass⟩ t ht
  rw [recordOf_steer_get8 d _ hst.one_le]
  change d.cS.wLoR ≤ (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1)
  exact B'.wLoR_le.trans h.1

/-- The upper recovery leaf of steer box 8 from budgets on the recovered runs. -/
theorem steerPrevNormVorticityUpperStatement_of_budget (B : ChiWBudgetOnRecovered) :
    SteerPrevNormVorticityUpperStatement := by
  intro d hst hn hG hgsol hhit hpre hpsol hB l hl c hc x hx h0x hass t ht
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have B' := B d hst hP hhit
  have h := chiW_bounds_of_budget d hst B' hP hl hc ⟨hx, h0x, hass⟩ t ht
  rw [recordOf_steer_get8 d _ hst.one_le]
  change (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1) ≤ d.cS.wHiR
  exact h.2.2.1.trans B'.Whid_le_wHiR

/-- The lower recovery leaf of steer box 7 from budgets on the recovered runs. -/
theorem steerTopLengthRatioLowerStatement_of_budget (B : ChiWBudgetOnRecovered) :
    SteerTopLengthRatioLowerStatement := by
  intro d hst hn hG hgsol hhit hpre hpsol hB l hl c hc x hx h0x hass t ht
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have B' := B d hst hP hhit
  have h := chiW_bounds_of_budget d hst B' hP hl hc ⟨hx, h0x, hass⟩ t ht
  have hχ₁ : 0 < steerChi1 d.pd d.j := by
    obtain ⟨hΓ, -, -, -, -, hbl, -⟩ := clocks_of_standing d hst
    refine steerChi1_pos_of_standing d hst hpsol ?_
    have : 0 ≤ 1 / (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    linarith [(ta_mem_of_standing d hst).1, hbl]
  rw [recordOf_steer_get7 d _ hst.one_le]
  change d.cS.chiRatLoR ≤
    ‖Readings.zeta (setupAt d.pd d.j).P (x t) (Fin.last d.j)‖ / steerChi1 d.pd d.j
  rw [le_div_iff₀ hχ₁]
  exact B'.chiRatLoR_le.trans h.2.1

/-- The upper recovery leaf of steer box 7 from budgets on the recovered runs. -/
theorem steerTopLengthRatioUpperStatement_of_budget (B : ChiWBudgetOnRecovered) :
    SteerTopLengthRatioUpperStatement := by
  intro d hst hn hG hgsol hhit hpre hpsol hB l hl c hc x hx h0x hass t ht
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have B' := B d hst hP hhit
  have h := chiW_bounds_of_budget d hst B' hP hl hc ⟨hx, h0x, hass⟩ t ht
  have hχ₁ : 0 < steerChi1 d.pd d.j := by
    obtain ⟨hΓ, -, -, -, -, hbl, -⟩ := clocks_of_standing d hst
    refine steerChi1_pos_of_standing d hst hpsol ?_
    have : 0 ≤ 1 / (Readout.stageSetup d.pd d.j).inp.Gam := by positivity
    linarith [(ta_mem_of_standing d hst).1, hbl]
  rw [recordOf_steer_get7 d _ hst.one_le]
  change ‖Readings.zeta (setupAt d.pd d.j).P (x t) (Fin.last d.j)‖ / steerChi1 d.pd d.j ≤
    d.cS.chiRatHiR
  rw [div_le_iff₀ hχ₁]
  exact h.2.2.2.trans B'.chiThi_le_chiRatHiR

/-- The lower recovery leaf of steer box 10 from budgets on the recovered runs. -/
theorem steerPrevNormVorticitySharpLowerStatement_of_budget (B : ChiWBudgetOnRecovered) :
    SteerPrevNormVorticitySharpLowerStatement := by
  intro d hst hn hG hgsol hhit hpre hpsol hB l hl c hc x hx h0x hass t ht
  have hP : GenPreSteerPath d := ⟨hG, hgsol, hpre, hpsol, hB⟩
  have B' := B d hst hP hhit
  have h := chiW_bounds_of_budget d hst B' hP hl hc ⟨hx, h0x, hass⟩ t ht
  rw [recordOf_steer_get10 d _ hst.one_le]
  change d.cS.wSharpLoR ≤ (x t).Omega (prevIdx d.j) / sigAt d.pd (d.j - 1)
  exact B'.wSharpLoR_le.trans h.1

end AffineCore.Skeleton.StageAux.RecoverSChiWGlue
