/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
public import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper

/-!
# Chart budgets from the standing assumptions

The tilt charts `arcsin (ehat 0)` are used only while every tilt stays below `π/2`. The chart
budgets `SteerCharts.SteerChartBudget`, `BlendChartBudgetR` and `BlendChartBudgetA` ask exactly that
for the tilt bands of the steer and blend boxes. Leaf data in standing meet them
(`steerChartBudget_of_standing`, `blendChartBudgetR_of_standing`, `blendChartBudgetA_of_standing`),
by the smallness of the tilts against `εs s*` that the schedule gives (`cbs_tilt_facts`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ChartBudgetsOfStanding

open Protocol Protocol.StageSetup BoxesGeneric Leaves SteerCharts

/-- For `j ≥ 1` the steering scale `ϖ` of stage `j` equals the tilt amplitude `tiltAmpAlong` of the
schedule at readout stage `j + 1`. -/
private theorem cbs_varpi_eq_tiltAmpAlong (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    varpiAt (protocolData W.CS P N1 k) j =
      tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (j + 1) := by
  change (Readout.inputs (protocolData W.CS P N1 k) j).Lam *
      (Readout.inputs (protocolData W.CS P N1 k) j).sAngle = _
  rw [← ReadoutDict.readout_Lam_succ W P N1 k j, ← ReadoutDict.readout_sTilt_succ W P N1 k j]
  change steerRate P (j + 1) (logGain P N1 k (j + 1)) * tiltAlong P N1 k
    (Protocol.readout W P N1 k).sigma (j + 1) =
    tiltAmplitude P (j + 1) (logGain P N1 k (j + 1)) _ _
  unfold steerRate tiltAmplitude tiltAlong
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For leaf data in standing, the clock law of the schedule holds for the readout clock sizes. -/
private theorem cbs_clockLaw_of (d : LeafData) (hst : GenStanding d) :
    SchedClockLaw d.W d.P d.N1 (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1 - 1) := by
  have hH := hst.hH
  rw [hst.hCdef] at hH
  rw [Nat.add_sub_cancel]
  refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
  exact hH.clock_all n hn (by omega)

/-- For leaf data in standing, the sum of the relative tilt caps `2 Cvth s_l` between an old layer
and the previous one is at most `(1 + εs) εs s*`. -/
theorem cbs_oldTilt_small (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hkk : kk.val ≤ d.j - 1) :
    (∑ l : Fin (d.j + 1), if kk < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l
      else 0) ≤ (1 + d.epsS) * (d.epsS * d.P.sStar) :=
  BoxesGrowth.sum_ite_oldTilt_le_of_standing hst kk hkk

/-- For leaf data in standing: `0 < s_j ≤ εs`, `0 < ϖ_j ≤ εs`, `2 Cvth s_j ≤ εs s*` and
`(Cphi + 2 Cvth) ϖ_j ≤ εs s*`. -/
theorem cbs_tilt_facts (d : LeafData) (hst : GenStanding d) :
    0 < tiltScaleAt d.pd d.j ∧ tiltScaleAt d.pd d.j ≤ d.epsS ∧ 0 < varpiAt d.pd d.j ∧
      varpiAt d.pd d.j ≤ d.epsS ∧ 2 * d.W.Cvth * tiltScaleAt d.pd d.j ≤ d.epsS * d.P.sStar ∧
      (d.W.Cphi + 2 * d.W.Cvth) * varpiAt d.pd d.j ≤ d.epsS * d.P.sStar := by
  have hj := hst.one_le
  obtain ⟨_, _, hS3, _, _⟩ := hst.hschedF (d.j + 1) (cbs_clockLaw_of d hst)
  dsimp only [LeafData.S] at hS3
  have hS3j := hS3.1 (d.j + 1) (by omega) le_rfl
  have hsEq : tiltScaleAt d.pd d.j =
      tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := by
    change Readout.tiltS d.pd d.j = _; exact BoxesGrowth.tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j
  have hϖEq : varpiAt d.pd d.j =
      tiltAmpAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) :=
    cbs_varpi_eq_tiltAmpAlong d.W d.P d.N1 d.k hj
  rw [hsEq, hϖEq]
  have hϖpos :
      0 < tiltAmpAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := by
    rw [hS3j.2.2.1]; exact mul_pos hst.sched.logGain_pos hS3j.1
  exact ⟨hS3j.1, hS3j.2.1, hϖpos, hS3j.2.2.2.1, hS3j.2.2.2.2.2.1, hS3j.2.2.2.2.2.2⟩

/-- For leaf data in standing, all tilt scales up to stage `j` are nonnegative. -/
theorem cbs_scale_nonneg (d : LeafData) (hst : GenStanding d) :
    ∀ l : ℕ, l ≤ d.j → 0 ≤ tiltScaleAt d.pd l := by
  intro l hl
  have := BoxesGrowth.sTilt_pos_of_standing hst l hl
  have heq : tiltScaleAt d.pd l = d.S.sTilt d.P d.N1 d.k (l + 1) := by
    change Readout.tiltS d.pd l = _
    exact (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k l).symm
  rw [heq]; exact this.le

/-- For leaf data in standing, the steer tilt bands stay below `π/2`: `SteerChartBudget`. -/
theorem steerChartBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    SteerChartBudget d.cS d.pd d.j := by
  have hW := hst.hW
  have hP := hst.hP
  have hS : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS := hst.hcSeq
  have hsc := cbs_scale_nonneg d hst
  have hεs := hst.hεs
  have hεs4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hs1 := hP.sStar_lt_one
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨_, _, hϖpos, _, hsq, hϖq⟩ := cbs_tilt_facts d hst
  refine ⟨by rw [hS]; change 0 ≤ d.W.cvth / 2; linarith [hW.cvth_pos], hsc, ?_, ?_⟩
  · intro k hk
    have hold := cbs_oldTilt_small d hst k
      (by have := Fin.le_def.1 hk; have : (prevIdx d.j).val = d.j - 1 := rfl; omega)
    have h2 : oldTiltSumS d.cS d.pd d.j k = ∑ l : Fin (d.j + 1),
        if k < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l else 0 := by
      unfold oldTiltSumS
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hS]; rfl
    have h1 : d.cS.phiPrevA * varpiAt d.pd d.j = 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j := by
      rw [hS]; rfl
    rw [h1, h2]
    have hCvϖ : 0 ≤ d.W.Cvth * varpiAt d.pd d.j := by have := hW.Cvth_gt; positivity
    have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
    nlinarith
  · rw [hS]
    change 2 * (d.W.Cphi + d.W.Cvth) * varpiAt d.pd d.j + 2 * d.W.Cvth * tiltScaleAt d.pd d.j <
      Real.pi / 2
    have hCvϖ : 0 ≤ d.W.Cvth * varpiAt d.pd d.j := by have := hW.Cvth_gt; positivity
    nlinarith [hW.Cvth_gt, hϖpos, hsq, hϖq, hCvϖ]

/-- For leaf data in standing, the recovered blend tilt bands stay within `(-π/2, π/2)`:
`BlendChartBudgetR`. -/
theorem blendChartBudgetR_of_standing (d : LeafData) (hst : GenStanding d) :
    BlendChartBudgetR d.cB d.pd d.j := by
  have hW := hst.hW
  have hP := hst.hP
  have hB : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq
  have hsc := cbs_scale_nonneg d hst
  have hεs := hst.hεs
  have hεs4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hs1 := hP.sStar_lt_one
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨hspos, hsle, _, _, _, _⟩ := cbs_tilt_facts d hst
  refine ⟨by rw [hB]; change 0 ≤ d.W.cvth; exact hW.cvth_pos.le, hsc, ?_, ?_, ?_⟩
  · intro k hk
    have hold := cbs_oldTilt_small d hst k
      (by have := Fin.le_def.1 hk; have : (prevIdx d.j).val = d.j - 1 := rfl; omega)
    have h2 : oldTiltSumBR d.cB d.pd d.j k = (1 / 2) * ∑ l : Fin (d.j + 1),
        if k < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l else 0 := by
      unfold oldTiltSumBR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hB]
      change (if k < l ∧ l ≤ prevIdx d.j then d.W.Cvth * tiltScaleAt d.pd l else 0) =
        1 / 2 * (if k < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l else 0)
      split_ifs <;> ring
    have hkF := hst.hsmall.blend_gronwall
    have hexp : Real.exp 1 ≤ 3 := by cega
    have hpr : d.cB.phiPrevR * tiltScaleAt d.pd d.j ≤ 3 / 2 * d.epsS := by
      rw [hB]
      change Real.exp 1 * d.L.kF * d.epsS * tiltScaleAt d.pd d.j ≤ 3 / 2 * d.epsS
      have hkF0 := hst.hL.kF_pos
      have h1 : Real.exp 1 * d.L.kF * d.epsS ≤ 3 * (1 / 2) := by
        calc Real.exp 1 * d.L.kF * d.epsS = Real.exp 1 * (d.L.kF * d.epsS) := by ring
          _ ≤ 3 * (1 / 2) := mul_le_mul hexp hkF (by positivity) (by norm_num)
      have : Real.exp 1 * d.L.kF * d.epsS * tiltScaleAt d.pd d.j ≤ 3 * (1 / 2) * d.epsS := by
        nlinarith
      linarith
    rw [h2]
    have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
    nlinarith
  · rw [hB]
    change -(Real.pi / 2) < (1 - d.L.kBlendDrift * d.epsS) * tiltScaleAt d.pd d.j
    have hb := hst.hsmall.blend_chi1
    have hg := hst.hL.kGrowthDrift_pos
    have : 0 ≤ (1 - d.L.kBlendDrift * d.epsS) := by nlinarith
    have := mul_nonneg this hspos.le
    linarith
  · rw [hB]
    change (1 + d.L.kBlendDrift * d.epsS) * tiltScaleAt d.pd d.j < Real.pi / 2
    have hb := hst.hsmall.blend_chi1
    have hg := hst.hL.kGrowthDrift_pos
    have : (1 + d.L.kBlendDrift * d.epsS) * tiltScaleAt d.pd d.j ≤ 2 * d.epsS := by
      have : 1 + d.L.kBlendDrift * d.epsS ≤ 2 := by nlinarith
      exact mul_le_mul this hsle hspos.le (by norm_num)
    linarith

/-- For leaf data in standing, the assumed blend tilt bands stay below `π/2`:
`BlendChartBudgetA`. -/
theorem blendChartBudgetA_of_standing (d : LeafData) (hst : GenStanding d) :
    BlendChartBudgetA d.cB d.pd d.j := by
  have hW := hst.hW
  have hP := hst.hP
  have hB : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq
  have hS : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS := hst.hcSeq
  have hsb := steerChartBudget_of_standing d hst
  have hsc := hsb.scale_nonneg
  have hεs := hst.hεs
  have hεs4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hs1 := hP.sStar_lt_one
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨hspos, hsle, _, _, _, _⟩ := cbs_tilt_facts d hst
  refine ⟨by rw [hB]; change 0 ≤ d.W.cvth / 2; linarith [hW.cvth_pos], hsc, ?_, ?_⟩
  · intro k hk
    have hold := cbs_oldTilt_small d hst k
      (by have := Fin.le_def.1 hk; have : (prevIdx d.j).val = d.j - 1 := rfl; omega)
    have h2 : BlendRates.oldTiltSumB d.cB d.pd d.j k = ∑ l : Fin (d.j + 1),
        if k < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l else 0 := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hB]; rfl
    have hpr : d.cB.phiPrevA * tiltScaleAt d.pd d.j ≤ d.epsS := by
      rw [hB]
      change StageAnalysis.blendScale d.W * tiltScaleAt d.pd d.j ≤ d.epsS
      unfold StageAnalysis.blendScale
      have hCv := hW.Cvth_gt
      have h16 : 1 / (16 * d.W.Cvth) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc 1 / (16 * d.W.Cvth) * tiltScaleAt d.pd d.j ≤ 1 * tiltScaleAt d.pd d.j :=
          mul_le_mul_of_nonneg_right h16 hspos.le
        _ ≤ d.epsS := by rw [one_mul]; exact hsle
    rw [h2]
    have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
    nlinarith
  · have h := hsb.top_lt
    rw [hB]; rw [hS] at h
    exact h

end ChartBudgetsOfStanding
end StageAux
end Skeleton
end AffineCore
