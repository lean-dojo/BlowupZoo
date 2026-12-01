/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Windows of the growth coefficients

We define the floors and ceilings `aLoG`, `aHiG`, `bLoG`, `bHiG` on the coefficients `acoef` and
`bcoef` of the growth equation of the newest layer, and the slope bounds `usLoG`, `usHiG`. Along a
growth run in the recovered growth boxes (`GrowthRecAt`) the coefficients stay in these windows
(`acoef_lower_of`, `acoef_upper_of`, `bcoef_window_of`), giving the step G windows `GrowthWindows`
(`growthWindows_of_standing`). We also define the log rate `ellG` of `ustar` with its derivative
`ustar_deriv_of_facts`, and the rate caps `fbCapG`, `rhoCapG`, `GcapG` and the rates `raG`, `rbG`,
with `bcoef_rate_of`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGTop

open BoxesGrowth Protocol Protocol.StageSetup Protocol.StageSetup.Boxes Leaves GrowthRates
  RecoverGParent RecoverGParentCore OldStrainState RecoverGOldRates

/-- In standing, a state in the recovered growth boxes is in the assumed ones. -/
theorem gAssumed_of_gRecovered (d : LeafData) (hst : GenStanding d) {y : StageState (d.j + 1)}
    (h : ((recordOf d).gBoxes d.pd d.j).InRecovered y) :
      ((recordOf d).gBoxes d.pd d.j).InAssumed y := by
  have hj := hst.one_le
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj] at h ⊢
  have hstrict := specs_strict (Readout.stageSetup d.pd d.j).P hst.hcG.strict
    (frozen_pos_of_standing hst d.cG.cap) hj
  unfold growthBoxes at h ⊢
  rw [Boxes.ofList_inRecovered] at h
  rw [Boxes.ofList_inAssumed]
  intro b hb
  obtain ⟨h1, h2⟩ := h.2 b hb
  obtain ⟨s1, s2⟩ := hstrict b hb
  exact ⟨le_trans s1.le h1, le_trans h2 s2.le⟩

/-- For a later stage, a state in the recovered growth boxes lies in the recovered band of every
entry of the growth list. -/
theorem recovered_of_mem (d : LeafData) (hj : 1 ≤ d.j) {x : StageState (d.j + 1)}
    (hrec : ((recordOf d).gBoxes d.pd d.j).InRecovered x) {b : BoxSpec d.j}
    (hb : b ∈ growthList d.cG d.pd d.j) : b.lo' ≤ b.f x ∧ b.f x ≤ b.hi' := by
  rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, growthBoxes_ofStage] at hrec
  exact ((Boxes.ofList_inRecovered _ _ x).1 hrec).2 b hb

/-- In standing, the ramp of the layer under the newest is `1` from the planting time on. -/
theorem growth_ramp_prev_one (d : LeafData) (hst : GenStanding d) {t : ℝ}
    (ht : (Readout.stageSetup d.pd d.j).tin ≤ t) :
    Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
      ⟨d.j - 1, by have := hst.one_le; omega⟩ = 1 := by
  have hj := hst.one_le
  have htin : (Readout.stageSetup d.pd d.j).P.tin ⟨d.j - 1, by omega⟩ = Readout.tIn d.pd
    (d.j - 1) :=
    Skeleton.ReadoutDict.stageOut_P_tin_eq d.pd d.j (d.j - 1) (by omega)
  have hGam : (Readout.stageSetup d.pd d.j).P.Gam ⟨d.j - 1, by omega⟩ =
      (Readout.inputs d.pd (d.j - 1)).Gam :=
    Skeleton.ReadoutDict.stageOut_P_Gam_eq d.pd d.j (d.j - 1) (by omega)
  obtain ⟨hΓ, hdone⟩ := hst.hH.ramp_done d.j hj (by omega)
  obtain ⟨ha, hb, hc, hd⟩ := hst.hH.times d.j hj (by omega)
  dsimp only [LeafData.S] at hΓ hdone ha hb hc hd
  have hdj : d.j = d.j - 1 + 1 := by omega
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tIn d.j = Readout.tIn d.pd (d.j - 1) := by
    conv_lhs => rw [hdj]
    exact Bridge.readout_tIn_succ d.W d.P d.N1 d.k (d.j - 1)
  have e2 : (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k d.j =
      (Readout.inputs d.pd (d.j - 1)).Gam := by
    conv_lhs => rw [hdj]
    exact Skeleton.ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k (d.j - 1)
  have e3 : (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) = (Readout.stageSetup d.pd d.j).tin :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  unfold Readings.ramp
  rw [htin, hGam, ← e1, ← e2]
  apply hst.hP.eta_one
  have := mul_le_mul_of_nonneg_left (by linarith :
    ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k d.j)⁻¹ ≤
      t - (Protocol.readout d.W d.P d.N1 d.k).tIn d.j) hΓ.le
  rwa [mul_inv_cancel₀ hΓ.ne'] at this

/-- For a later stage, the frozen tilt amplitude `varpi` is the schedule tilt amplitude along the
readout scales. -/
private theorem varpi_eq_tiltAmpAlong (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cap : CapConsts) {j : ℕ} (hj : 1 ≤ j) :
    (Frozen.ofStage cap (protocolData W.CS P N1 k) j).varpi =
      tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (j + 1) := by
  change (Readout.inputs (protocolData W.CS P N1 k) j).Lam *
      (Readout.inputs (protocolData W.CS P N1 k) j).sAngle = _
  rw [← Skeleton.ReadoutDict.readout_Lam_succ W P N1 k j,
    ← Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k j]
  change steerRate P (j + 1) (logGain P N1 k (j + 1)) * tiltAlong P N1 k
    (Protocol.readout W P N1 k).sigma (j + 1) =
    tiltAmplitude P (j + 1) (logGain P N1 k (j + 1)) _ _
  unfold steerRate tiltAmplitude tiltAlong
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- In standing with `vthOldHiA = 2 Cvth`, every older tilt sum is at most `(1 + εs) εs s*`. -/
private theorem oldTiltSum_small (d : LeafData) (hst : GenStanding d)
    (hvA : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (kk : Fin (d.j + 1))
    (hkk : kk.val ≤ d.j - 1) :
    oldTiltSum d.cG d.pd d.j kk ≤ (1 + d.epsS) * (d.epsS * d.P.sStar) := by
  unfold oldTiltSum
  rw [hvA]
  exact sum_ite_oldTilt_le_of_standing hst kk hkk

/-- In standing, with the tilt bands and hypothesis constants given by the letters, the chart budget
holds. -/
theorem chartBudget_ofLetters (d : LeafData) (hst : GenStanding d)
    (hvLoA : d.cG.box.vthOldLoA = d.W.cvth / 2) (hvA : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (hpA : d.cG.box.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth))
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) : ChartBudget d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hP := hst.hP
  obtain ⟨_, _, hS3, hS4, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS3 hS4
  have hεs := hst.hεs
  have hεs4 : d.epsS ≤ 1 / 4 := by
    have h1 := hst.hsmall.epss_le_eps
    have h2 := hst.hεle
    have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
      (min_le_left _ _)
    linarith
  have hs1 := hP.sStar_lt_one
  refine ⟨by rw [hvLoA]; linarith [hW.cvth_pos],
    by rw [hvA]; linarith [hW.Cvth_gt], fun kk hkk ↦ ?_⟩
  have hϖeq := varpi_eq_tiltAmpAlong d.W d.P d.N1 d.k d.cG.cap hj
  have hϖpos := varpi_pos d hst
  have hS3j := hS3.1 (d.j + 1) (by omega) le_rfl
  have hϖ : d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ 2 *
    (d.epsS * d.P.sStar) := by
    rw [hpA]
    have h7 := hS3j.2.2.2.2.2.2
    have hϖ' : (Frozen.ofStage d.cG.cap d.pd d.j).varpi =
        tiltAmpAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := hϖeq
    rw [hϖ']
    rw [hϖ'] at hϖpos
    have hcv := mul_pos (lt_trans zero_lt_one hW.Cvth_gt) hϖpos
    nlinarith [hW.Cvth_gt, hϖpos, hcv, h7]
  have hold := oldTiltSum_small d hst hvA kk
    (by have := Fin.le_def.1 hkk; have : (prevIdx d.j).val = d.j - 1 := rfl; omega)
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
  have h2 : (1 + d.epsS) * (d.epsS * d.P.sStar) ≤ 5 / 4 * (1 / 4) := by nlinarith
  linarith

/-- In standing, with the top tilt and vorticity bands given by the letters, the sign facts
`VthTopSigns` hold. -/
theorem vthTopSigns_ofLetters (d : LeafData) (hst : GenStanding d)
    (h1 : d.cG.box.vthTopLoA = 0) (h2 : d.cG.box.vthTopHiR = 1)
    (h3 : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS) (h4 : d.cG.box.OmOldLoA = d.W.cW / 2)
    (h5 : d.cG.box.phiTopR1 = 0) (h6 : d.cG.box.phiTopR2 = 1)
    (h7 : d.cG.box.vthTopHiA = 2 * d.W.Cvth) (hvA : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) : VthTopSigns d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hP := hst.hP
  have hεs := hst.hεs
  refine ⟨by rw [h1], by rw [h2], ?_, by rw [h4]; linarith [hW.cW_pos], by rw [h5], by rw [h6],
    fun kk hkk ↦ ?_, ?_⟩
  · rw [h3]; nlinarith [hst.hL.kGrowthDrift_pos, hεs]
  · obtain ⟨_, _, hS3, _, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
    dsimp only [LeafData.S] at hS3
    have hold := oldTiltSum_small d hst hvA kk (by omega)
    have hsq := (hS3.1 (d.j + 1) (by omega) le_rfl).2.2.2.2.2.1
    have hsEq : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
        tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := by
      change Readout.tiltS d.pd (Fin.last d.j).val = _
      rw [Fin.val_last]; exact tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j
    rw [h7, hsEq]
    have hεs4 : d.epsS ≤ 1 / 4 := by
      have hh1 := hst.hsmall.epss_le_eps
      have hh2 := hst.hεle
      have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
        (min_le_left _ _)
      linarith
    have hs1 := hP.sStar_lt_one
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
    have h2' : (1 + d.epsS) * (d.epsS * d.P.sStar) ≤ 5 / 4 * (1 / 4) := by nlinarith
    linarith
  · obtain ⟨_, _, hS3, _, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
    dsimp only [LeafData.S] at hS3
    have hsq := (hS3.1 (d.j + 1) (by omega) le_rfl).2.2.2.2.2.1
    have hsEq : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
        tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) := by
      change Readout.tiltS d.pd (Fin.last d.j).val = _
      rw [Fin.val_last]; exact tiltS_eq_tiltAlong d.W d.P d.N1 d.k d.j
    rw [h7, hsEq]
    have hεs4 : d.epsS ≤ 1 / 4 := by
      have hh1 := hst.hsmall.epss_le_eps
      have hh2 := hst.hεle
      have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
        (min_le_left _ _)
      linarith
    have hs1 := hP.sStar_lt_one
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hes : d.epsS * d.P.sStar ≤ 1 / 4 := by nlinarith
    linarith

/-- The frequency `N P N1 (d.j + 1)` of the newest layer. -/
@[expose] def NTopG (d : LeafData) : ℝ := N d.P d.N1 (d.j + 1)

/-- The floor on `acoef` of the newest layer during growth: the gradient numerator minus the base
amplitude, over `N (1 + 2 kGrowthDrift εs)`. -/
@[expose] def aLoG (d : LeafData) : ℝ :=
  (gNumG d - |d.P.A0|) / (NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS)))

/-- The newest layer of the stage planting has frequency `NTopG`. -/
theorem NTopG_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) = NTopG d := by
  unfold NTopG
  rw [← Fin.val_last d.j]
  exact ReadoutAlong.stageSetup_P_Nlay d.W d.P d.N1 d.k d.j (Fin.last d.j)

/-- Along a growth run with the chart budget, the newest covector and the one below it stay
upward. -/
theorem run_charts_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (t : ℝ) (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 1 ∧
    0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t)
      ⟨d.j - 1, by have := hst.one_le; omega⟩ 1 ∧
    (∀ k : Fin (d.j + 1), k < Fin.last d.j → 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P
      (x t) k 1) := by
  have ⟨hx, _, _⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hT2 : 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 1 :=
    lt_of_le_of_lt hth.z2 ((hx.mem t ht (Fin.last d.j)).2.2 (by simp))
  have hP2 : 0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ 1 :=
    lt_of_le_of_lt hth.z2 ((hx.mem t ht ⟨d.j - 1, by omega⟩).2.2 (by simp; omega))
  refine ⟨hT2, hP2, fun k hk ↦ ?_⟩
  have hkv := Fin.lt_def.1 hk
  simp only [Fin.val_last] at hkv
  exact zeta2_pos_of d hst hcb hrun k (by change k.val ≤ d.j - 1; omega) t ht

/-- The recovered bands of the growth boxes used by the coefficient windows, at one state: covector
length, top relative tilt, tilt, vorticity and amplitude of the layer below the newest, and the
older amplitudes. -/
structure GrowthRecAt (d : LeafData) (y : StageState (d.j + 1)) : Prop where
  /-- The newest covector length lies in its recovered band. -/
  chi : (specChi d.cG d.pd d.j).lo' ≤ (specChi d.cG d.pd d.j).f y ∧
    (specChi d.cG d.pd d.j).f y ≤ (specChi d.cG d.pd d.j).hi'
  /-- The top relative tilt lies in its recovered band. -/
  vth : (specVthTop d.cG d.pd d.j).lo' ≤ (specVthTop d.cG d.pd d.j).f y ∧
    (specVthTop d.cG d.pd d.j).f y ≤ (specVthTop d.cG d.pd d.j).hi'
  /-- The tilt of the layer below the newest lies in its recovered band. -/
  phiPrev : (specPhiPrev d.cG d.pd d.j).lo' ≤ (specPhiPrev d.cG d.pd d.j).f y ∧
    (specPhiPrev d.cG d.pd d.j).f y ≤ (specPhiPrev d.cG d.pd d.j).hi'
  /-- The vorticity of the layer below the newest lies in its recovered band. -/
  omPrev : (specOmPrev d.cG d.pd d.j).lo' ≤ (specOmPrev d.cG d.pd d.j).f y ∧
    (specOmPrev d.cG d.pd d.j).f y ≤ (specOmPrev d.cG d.pd d.j).hi'
  /-- The gradient amplitude of the layer below the newest lies in its recovered band. -/
  aPrev : (specAPrev d.cG d.pd d.j).lo' ≤ (specAPrev d.cG d.pd d.j).f y ∧
    (specAPrev d.cG d.pd d.j).f y ≤ (specAPrev d.cG d.pd d.j).hi'
  /-- Each older gradient amplitude lies in its band. -/
  aOld : ∀ i : ℕ, i < d.j - 1 → (specAOld d.cG d.pd d.j i).lo ≤ (specAOld d.cG d.pd d.j i).f y ∧
    (specAOld d.cG d.pd d.j i).f y ≤ (specAOld d.cG d.pd d.j i).hi

/-- In standing, a state in the recovered growth boxes satisfies `GrowthRecAt`. -/
theorem growthRecAt_of_recovered (d : LeafData) (hst : GenStanding d) {y : StageState (d.j + 1)}
    (hrec : ((recordOf d).gBoxes d.pd d.j).InRecovered y) : GrowthRecAt d y :=
  have hj := hst.one_le
  ⟨recovered_of_mem d hj hrec (BootBReadback.specChi_mem d.cG d.pd d.j),
    recovered_of_mem d hj hrec (BootBReadback.specVthTop_mem d.cG d.pd d.j),
    recovered_of_mem d hj hrec (BootBReadback.specPhiPrev_mem d.cG d.pd d.j),
    recovered_of_mem d hj hrec (BootBReadback.specOmPrev_mem d.cG d.pd d.j),
    recovered_of_mem d hj hrec (BootBReadback.specAPrev_mem d.cG d.pd d.j),
    fun i hi ↦ assumed_of_mem d hj (gAssumed_of_gRecovered d hst hrec)
      (BootBReadback.specAOld_mem d.cG d.pd d.j (i := i) hi)⟩

/-- In a growth record with the values of the letters, the vorticity of the layer below the newest
is zero. -/
theorem omPrev_eq_zero_of_rec (d : LeafData) (hv : GrowthValues d) {y : StageState (d.j + 1)}
    (hy : GrowthRecAt d y) : y.Omega ⟨d.j - 1, by omega⟩ = 0 := by
  have h' : -(d.cG.box.OmPrevLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j)) ≤
      y.Omega (prevIdx d.j) ∧
      y.Omega (prevIdx d.j) ≤ d.cG.box.OmPrevHiR * (Frozen.ofStage d.cG.cap d.pd d.j).sig
        (prevIdx d.j) := hy.omPrev
  rw [hv.OmPrevLoR, hv.OmPrevHiR, zero_mul, neg_zero] at h'
  exact le_antisymm h'.2 h'.1

/-- In a growth record with the top tilt band of the letters, the relative tilt of the newest layer
lies between `(1 - k ε_s) sAngG d` and `sAngG d`. -/
theorem relTilt_top_mem_of_rec (d : LeafData)
    (hvLoR : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS) (hvHiR : d.cG.box.vthTopHiR = 1)
    {y : StageState (d.j + 1)} (hy : GrowthRecAt d y) :
    (1 - d.L.kGrowthDrift * d.epsS) * sAngG d ≤
        relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ∧
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ≤ sAngG d := by
  have h' : d.cG.box.vthTopLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ∧
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ≤
      d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := hy.vth
  rw [hvLoR, hvHiR, sAngG_eq, one_mul] at h'
  exact h'

/-- Along a growth run with the recovered bands, `acoef` of the newest layer stays at least
`aLoG`. -/
theorem acoef_lower_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) (haPrevR : d.cG.box.aPrevR = aPrevTolG d)
    (haOldA : d.cG.box.aOldA = 2 * (d.L.kAmpHold * d.epsS))
    (hvLoR : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS) (hvHiR : d.cG.box.vthTopHiR = 1)
    (hchiHiR : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS))
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS)
    (hA0 : |d.P.A0| ≤ gNumG d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      aLoG d ≤ Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
        := by
  have ⟨_, _, hass⟩ := hrun
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS15
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hεs4 : d.epsS ≤ 1 / 4 := by
    have hh1 := hst.hsmall.epss_le_eps
    have hh2 := hst.hεle
    have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
      (min_le_left _ _)
    linarith
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  have hσj : 0 < sigJ d := by
    have := hst.hH.sigma_pos d.j (by omega)
    dsimp only [LeafData.S] at this
    exact this
  intro t ht
  obtain ⟨hT2, _, hall⟩ := run_charts_of d hst hcb hrun t ht
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  have hchi : ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤
      1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    have h := ((hF t ht).chi).2
    rw [← hchiHiR]; exact h
  have hϑ := relTilt_top_mem_of_rec d hvLoR hvHiR (hF t ht)
  have hAprev : (1 - aPrevTolG d) * sigJ d ^ 2 ≤
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ := by
    have h := ((hF t ht).aPrev).1
    have h' : 1 - d.cG.box.aPrevR ≤
        ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
          (prevIdx d.j) := h
    unfold ampRatio at h'
    rw [sigJ_eq d hj, haPrevR, le_div_iff₀ (by positivity)] at h'
    exact h'
  have hθprev : thetaIdx (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    rw [relTilt_eq_thetaIdx _ _ (Fin.last d.j) (by simp; omega)]; congr 1
  have hwprev := growth_ramp_prev_one d hst ht.1
  have hsinlo : Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) ≤
      Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ hϑ.1
    · nlinarith [hs.1, hKεs]
    · linarith [hϑ.2, hs.2]
  have hsin0 : 0 ≤ Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, hKεs]) (by linarith)
  have hA0' : 0 ≤ 1 - aPrevTolG d := by
    have := aPrevTolG_le_half d hst; linarith only [this]
  have hA0eq : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  unfold aLoG
  rw [← hA0eq]
  refine GrowthReadings.acoef_floor_of_windows_abs d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
    (x t)
    (Fin.last d.j) ⟨d.j - 1, by omega⟩ (Fin.lt_def.2 (by simp; omega)) (gNumG d)
    (NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS)))
    (by rw [hA0eq]; exact hA0) hT2 hall
    (by rw [NTopG_eq]; exact hN)
    (by rw [NTopG_eq]; exact mul_le_mul_of_nonneg_left hchi hN.le) (fun k hk ↦ ?_) ?_
  · obtain ⟨hθ0, hθ1⟩ := thetaIdx_top_window_of d hst hcb hb (hass t ht) k hk
    have hsin : 0 ≤ Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hA : 0 ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k := by
      have hkv := Fin.lt_def.1 hk
      simp only [Fin.val_last] at hkv
      rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
      · have h := ((hF t ht).aOld k.val hlt).1
        have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
        have h' : 1 - d.cG.box.aOldA ≤
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
              (layerIdx d.j k.val) := h
        rw [hidx] at h'
        unfold ampRatio at h'
        have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := by
          change 0 < Readout.sigma d.pd k.val
          have h := hst.hH.sigma_pos (k.val + 1) (by omega)
          dsimp only [LeafData.S] at h
          rw [Bridge.readout_sigma_succ] at h
          exact h
        rw [haOldA, le_div_iff₀ (by positivity)] at h'
        have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
        have : 0 ≤ 1 - 2 * (d.L.kAmpHold * d.epsS) := by
          have := hst.hsmall.ampHold_eps; linarith
        exact le_trans (mul_nonneg this (sq_nonneg _)) h'
      · have hkeq : k = ⟨d.j - 1, by omega⟩ := Fin.ext (by change k.val = d.j - 1; omega)
        rw [hkeq]
        exact le_trans (mul_nonneg hA0' (sq_nonneg _)) hAprev
    change 0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k *
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k *
      Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j))
    have hw0 : 0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k := by
      unfold Readings.ramp
      change 0 ≤ d.P.eta _
      exact (eta_mem_unit hst.hP _).1
    exact mul_nonneg (mul_nonneg hw0 hA) hsin
  · change gNumG d ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t ⟨d.j - 1, _⟩ *
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, _⟩ *
      Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, _⟩ (Fin.last d.j))
    rw [hwprev, one_mul, hθprev]
    unfold gNumG
    exact mul_le_mul hAprev hsinlo hsin0 (le_trans (by positivity) hAprev)

/-- The ceiling on `acoef` of the newest layer during growth. -/
@[expose] def aHiG (d : LeafData) : ℝ :=
  (|d.P.A0| + (1 + (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d)) * (sigJ d ^ 2 / (1 - d.epsS ^ 2))) /
    (NTopG d * (1 - d.L.kGrowthDrift * d.epsS))

/-- A sum over the layers below the newest is a sum over `range j`. -/
private theorem sum_fin_lt_last_eq (j : ℕ) (f : ℕ → ℝ) :
    (∑ l : Fin (j + 1), if l < Fin.last j then f l.val else 0) = ∑ l ∈ Finset.range j, f l := by
  have hpt : (∑ l : Fin (j + 1), if l < Fin.last j then f l.val else 0) =
      ∑ l : Fin (j + 1), (fun n : ℕ ↦ if n < j then f n else 0) l.val := by rfl
  rw [hpt, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < j then f n else 0) (j + 1),
    ← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Along a growth run with the recovered bands, `acoef` of the newest layer stays at most
`aHiG`. -/
private theorem acoef_upper_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    (hb : VthTopSigns d) (haPrevR : d.cG.box.aPrevR = aPrevTolG d)
    (haOldA : d.cG.box.aOldA = 2 * (d.L.kAmpHold * d.epsS))
    (hchiLoR : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤ aHiG d
        := by
  have ⟨_, _, hass⟩ := hrun
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hS1, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS15
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hεs4 : d.epsS ≤ 1 / 4 := by
    have hh1 := hst.hsmall.epss_le_eps
    have hh2 := hst.hεle
    have : min (min (1 / 4 : ℝ) d.P.sStar) d.W.Ctl ≤ 1 / 4 := (min_le_left _ _).trans
      (min_le_left _ _)
    linarith
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσdef
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσdef, Bridge.readout_sigma_succ]; rfl
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦
    lt_of_lt_of_le zero_lt_one (hS1.2.1 q hq)
  set aTol := (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d) with haTol
  have hTolOld : 2 * (d.L.kAmpHold * d.epsS) ≤ aTol := by
    rw [haTol]; have := aPrevTolG_nonneg d hst; linarith only [this]
  have hTolPrev : aPrevTolG d ≤ aTol := by
    rw [haTol]; have := mul_pos hst.hL.kAmpHold_pos hεs; linarith only [this]
  intro t ht
  obtain ⟨hT2, _, hall⟩ := run_charts_of d hst hcb hrun t ht
  have hAcap : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      0 ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k ∧
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k ≤ (1 + aTol) * σ (k.val + 1) ^ 2 := by
    intro k hk
    have hkv := Fin.lt_def.1 hk
    simp only [Fin.val_last] at hkv
    have hσk := hσpos (k.val + 1) (by omega)
    have hrat : 1 - aTol ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k / σ
      (k.val + 1) ^ 2 ∧
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k / σ (k.val + 1) ^ 2 ≤ 1 + aTol := by
      rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
      · have h := (hF t ht).aOld k.val hlt
        have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
        have h' : 1 - d.cG.box.aOldA ≤
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
              (layerIdx d.j k.val) ∧
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
              (layerIdx d.j k.val) ≤ 1 + d.cG.box.aOldA := h
        rw [hidx] at h'
        unfold ampRatio at h'
        rw [hsigEq, haOldA] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      · have hkeq : k = prevIdx d.j := Fin.ext (by change k.val = d.j - 1; omega)
        have h := (hF t ht).aPrev
        have h' : 1 - d.cG.box.aPrevR ≤
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
              (prevIdx d.j) ∧
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
              (prevIdx d.j) ≤ 1 + d.cG.box.aPrevR := h
        unfold ampRatio at h'
        rw [hsigEq, haPrevR, ← hkeq] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hσ2 : 0 < σ (k.val + 1) ^ 2 := by positivity
    rw [le_div_iff₀ hσ2, div_le_iff₀ hσ2] at hrat
    have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    have hTol1 : aTol ≤ 1 := by
      rw [haTol]
      have h1 := hst.hsmall.ampHold_eps
      have h2 := aPrevTolG_le_half d hst
      linarith only [h1, h2, hε4]
    exact ⟨le_trans (mul_nonneg (by linarith) hσ2.le) hrat.1, hrat.2⟩
  have hchi : 1 - d.L.kGrowthDrift * d.epsS ≤
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ := by
    have h := ((hF t ht).chi).1
    rw [← hchiLoR]; exact h
  have hℓ : 0 < NTopG d * (1 - d.L.kGrowthDrift * d.epsS) := by nlinarith
  have hcapsum : (∑ k : Fin (d.j + 1), if k < Fin.last d.j then
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k else 0) ≤
      (1 + aTol) * (sigJ d ^ 2 / (1 - d.epsS ^ 2)) := by
    have h1 : (∑ k : Fin (d.j + 1), if k < Fin.last d.j then
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k else 0) ≤
        ∑ k : Fin (d.j + 1), if k < Fin.last d.j then (1 + aTol) * σ (k.val + 1) ^ 2 else 0 := by
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      split_ifs with hk
      · exact (hAcap k hk).2
      · exact le_rfl
    refine h1.trans ?_
    rw [sum_fin_lt_last_eq d.j (fun p ↦ (1 + aTol) * σ (p + 1) ^ 2), ← Finset.mul_sum]
    have h1e : 0 ≤ 1 + aTol := by linarith
    apply mul_le_mul_of_nonneg_left _ h1e
    have h5 := (hS1.2.2.2.2.1 d.j (by omega)).2
    have hsub : (∑ p ∈ Finset.range d.j, σ (p + 1) ^ 2) ≤ ∑ q ∈ Finset.range (d.j + 1), σ q ^ 2
      := by
      rw [Finset.sum_range_succ']
      have : 0 ≤ σ 0 ^ 2 := sq_nonneg _
      linarith
    have hden : 0 < 1 - d.epsS ^ 2 := by nlinarith
    rw [le_div_iff₀ hden]
    unfold sigJ
    calc (∑ p ∈ Finset.range d.j, σ (p + 1) ^ 2) * (1 - d.epsS ^ 2)
        ≤ (∑ q ∈ Finset.range (d.j + 1), σ q ^ 2) * (1 - d.epsS ^ 2) :=
          mul_le_mul_of_nonneg_right hsub hden.le
      _ ≤ σ d.j ^ 2 := by linarith
  have hB : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| + ∑ k : Fin (d.j + 1), if k < Fin.last d.j then
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k else 0 := by
    apply add_nonneg (abs_nonneg _)
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    split_ifs with hk
    · exact (hAcap k hk).1
    · exact le_rfl
  have hceil := GrowthReadings.acoef_ceiling_of_windows_abs d.pd.pr.eta
    (Readout.stageSetup d.pd d.j).P t
    (x t) (Fin.last d.j) (NTopG d * (1 - d.L.kGrowthDrift * d.epsS))
    (fun k ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k) hℓ hT2 hall
    (by rw [NTopG_eq]; exact hN) (by rw [NTopG_eq]; exact mul_le_mul_of_nonneg_left hchi hN.le) hB
    (fun k hk ↦ by
      obtain ⟨hθ0, hθ1⟩ := thetaIdx_top_window_of d hst hcb hb (hass t ht) k hk
      have hsin1 := Real.sin_le_one (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k
        (Fin.last d.j))
      have hsin0 : 0 ≤ Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
      have hw : 0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k ∧
          Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k ≤ 1 := by
        unfold Readings.ramp
        change 0 ≤ d.P.eta _ ∧ d.P.eta _ ≤ 1
        exact eta_mem_unit hst.hP _
      have hA := (hAcap k hk).1
      change Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k *
          Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k *
          Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j)) ≤
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k
      calc Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k *
            Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k *
            Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j))
          ≤ 1 * Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw.2 hA) hsin1 hsin0 (by positivity)
        _ = _ := by ring)
  refine hceil.trans ?_
  have hA0eq : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  rw [hA0eq]
  unfold aHiG
  apply div_le_div_of_nonneg_right _ hℓ.le
  linarith [hcapsum]

/-- The floor on `bcoef` of the newest layer during growth. -/
@[expose] def bLoG (d : LeafData) : ℝ :=
  NTopG d * (1 - d.L.kGrowthDrift * d.epsS) * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d)

/-- The ceiling on `bcoef` of the newest layer during growth. -/
@[expose]
def bHiG (d : LeafData) : ℝ := NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) * Real.sin (sAngG d)

/-- The floor `sqrt (bLoG / aHiG)` on the growing-mode slope. -/
@[expose] def usLoG (d : LeafData) : ℝ := Real.sqrt (bLoG d / aHiG d)

/-- The ceiling `sqrt (bHiG / aLoG)` on the growing-mode slope. -/
@[expose] def usHiG (d : LeafData) : ℝ := Real.sqrt (bHiG d / aLoG d)

/-- Along a growth run with the recovered bands, `bcoef` of the newest layer is positive and lies in
`[bLoG, bHiG]`. -/
theorem bcoef_window_of (d : LeafData) (hst : GenStanding d)
    (hvLoR : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS) (hvHiR : d.cG.box.vthTopHiR = 1)
    (hpR : d.cG.box.phiPrevR = 0) (hchiLoR : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS)
    (hchiHiR : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS))
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
      bLoG d ≤ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
      Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤ bHiG d := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  intro t ht
  have hchi := (hF t ht).chi
  have hchi' : 1 - d.L.kGrowthDrift * d.epsS ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
    (x t) (Fin.last d.j)‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤ 1 + 2 *
        (d.L.kGrowthDrift * d.epsS) := by
    rw [← hchiLoR, ← hchiHiR]; exact hchi
  have hϑ := relTilt_top_mem_of_rec d hvLoR hvHiR (hF t ht)
  have hφprev : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := by
    have h := (hF t ht).phiPrev
    have h' : -(d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi) ≤
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ∧
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ≤
        d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := h
    rw [hpR, zero_mul, neg_zero] at h'
    exact le_antisymm h'.2 h'.1
  have hφtop : tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    unfold relTilt
    rw [dite_eq_right (by simp; omega)]
    have hidx : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩
      := Fin.ext (by simp)
    rw [hidx]
    have hprev' : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := hφprev
    rw [hprev', sub_zero]
  have hbeq : Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ *
        Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    rw [GrowthReadings.bcoef_eq_chart, NTopG_eq]
    change NTopG d * _ * Real.sin
        (tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) = _
    rw [hφtop]
  have hsinlo : Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) ≤
      Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ hϑ.1
    · nlinarith [hs.1, hKεs]
    · linarith [hϑ.2, hs.2]
  have hsinhi : Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) ≤ Real.sin
    (sAngG d) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ (by linarith [hs.2]) hϑ.2
    nlinarith [hs.1, hKεs, hϑ.1]
  have hsinpos : 0 < Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, hKεs]) (by linarith)
  rw [hbeq]
  unfold bLoG bHiG
  have h1K : 0 ≤ 1 - d.L.kGrowthDrift * d.epsS := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos (mul_pos hN (lt_of_lt_of_le (by linarith) hchi'.1))
      (lt_of_lt_of_le hsinpos hsinlo)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hchi'.1 hN.le) hsinlo hsinpos.le
      (mul_nonneg hN.le (h1K.trans hchi'.1))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hchi'.2 hN.le) hsinhi (hsinpos.le.trans hsinlo)
      (mul_nonneg hN.le (by have := hst.hL.kGrowthDrift_pos; positivity))

/-- In standing, the base amplitude is below the gradient numerator `gNumG`. -/
theorem A0_lt_gNumG (d : LeafData) (hst : GenStanding d)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) : |d.P.A0| < gNumG d := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hS1, _, _, _, _, _, hS7, _, hS9, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS7 hS9
  have hA0 : 1 ≤ d.P.A0 := hst.hP.one_le_A0
  rw [abs_of_nonneg (by linarith)]
  have h7 := hS7.2.2.1 (d.j + 1) (by omega) le_rfl
  have hU : TimeRegularity.unitU (Protocol.readout d.W d.P d.N1 d.k).sigma
      (rateAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma) (d.j + 1) =
      sigJ d * (sigJ d * Real.sin (sAngG d)) := by rfl
  rw [hU] at h7
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  have hAεs : aPrevTolG d ≤ 1 / 2 := aPrevTolG_le_half d hst
  have hεs6 : d.epsS ≤ 1 / 6 := by
    have h1 := hst.hsmall.theta0_eps
    have h2 := hst.hDom.kTheta0_dom
    have h3 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  have hσ : 0 < sigJ d := by
    have := hst.hH.sigma_pos d.j (by omega); dsimp only [LeafData.S] at this; exact this
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hhalf : Real.sin (sAngG d) ≤ 2 * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) := by
    have h2x : Real.sin (sAngG d) = 2 * Real.sin (sAngG d / 2) * Real.cos (sAngG d / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have hsin2 : 0 ≤ Real.sin (sAngG d / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2, Real.pi_pos])
    have hmono : Real.sin (sAngG d / 2) ≤ Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1]) _ (by nlinarith)
      nlinarith [hs.2, hK0, hs.1]
    rw [h2x]
    nlinarith [Real.cos_le_one (sAngG d / 2), hsin2, hmono]
  unfold gNumG
  have hσ2 : 0 < sigJ d ^ 2 := by positivity
  have e2 : d.epsS * (sigJ d ^ 2 * Real.sin (sAngG d)) ≤
      (1 / 3) * (sigJ d ^ 2 * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d)) := by
    have hss : 0 ≤ sigJ d ^ 2 * Real.sin (sAngG d) :=
      mul_nonneg hσ2.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith))
    nlinarith [hhalf, hσ2, hεs6, hss]
  have e3 : (1 / 3) * (sigJ d ^ 2 * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d)) <
      (1 - aPrevTolG d) * sigJ d ^ 2 * Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) := by
    nlinarith
  linarith

/-- With growth constants from the letters, the value facts `GrowthValues` hold. -/
theorem growthValues_ofLetters (d : LeafData)
    (hcG : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) : GrowthValues d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hcG]; rfl)

/-- The windows of step G along a run: `acoef` and `bcoef` of the newest layer in their floors and
ceilings, `bcoef` positive, and `ustar` continuous and between `usLoG` and `usHiG`. -/
structure GrowthWindows (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop where
  /-- `acoef` stays at least `aLoG`. -/
  acoef_lo : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    aLoG d ≤ Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  /-- `acoef` stays at most `aHiG`. -/
  acoef_hi : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤ aHiG d
  /-- `bcoef` stays positive. -/
  bcoef_pos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    0 < Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)
  /-- `bcoef` stays at least `bLoG`. -/
  bcoef_lo : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    bLoG d ≤ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)
  /-- `bcoef` stays at most `bHiG`. -/
  bcoef_hi : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤ bHiG d
  /-- `ustar` is continuous along the run. -/
  ustar_cont : ContinuousOn
    (fun t ↦ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j))
    (Icc (Readout.stageSetup d.pd d.j).tin c)
  /-- `ustar` stays at least `usLoG`. -/
  ustar_lo : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    usLoG d ≤ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  /-- `ustar` stays at most `usHiG`. -/
  ustar_hi : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤ usHiG d

/-- In standing, `bLoG ≥ 0`. -/
theorem bLoG_nonneg (d : LeafData) (hst : GenStanding d)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) : 0 ≤ bLoG d := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  unfold bLoG
  refine mul_nonneg (mul_nonneg hN.le (by linarith)) ?_
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, hKεs])
    (by nlinarith [hs.2, hK0, Real.pi_pos, hs.1])

/-- In standing, `aLoG > 0`. -/
theorem aLoG_pos (d : LeafData) (hst : GenStanding d)
    (hC : d.C = StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) : 0 < aLoG d := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  unfold aLoG
  exact div_pos (by linarith [A0_lt_gNumG d hst hC]) (by positivity)

/-- In standing with the value facts, a growth run with the recovered bands satisfies the step G
windows. -/
theorem growthWindows_of_facts (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) : GrowthWindows d c x
      := by
  have ⟨hx, _, _⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hC := hst.hCdef
  have hcb : ChartBudget d := chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hC
  have hb : VthTopSigns d := vthTopSigns_ofLetters d hst hv.vthTopLoA hv.vthTopHiR
    (by rw [hv.vthTopLoR]) hv.OmOldLoA hv.phiTopR1 hv.phiTopR2 hv.vthTopHiA hv.vthOldHiA hC
  have hA0 := A0_lt_gNumG d hst hC
  have hlo := acoef_lower_of d hst hcb hb hv.aPrevR hv.aOldA hv.vthTopLoR hv.vthTopHiR
    hv.chiHiR hC hA0.le hrun hF
  have hhi := acoef_upper_of d hst hcb hb hv.aPrevR hv.aOldA hv.chiLoR hC hrun hF
  have hbw := bcoef_window_of d hst hv.vthTopLoR hv.vthTopHiR hv.phiPrevR hv.chiLoR hv.chiHiR hC hF
  have haLo := aLoG_pos d hst hC
  have hapos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) :=
    fun t ht ↦ lt_of_lt_of_le haLo (hlo t ht)
  refine ⟨hlo, hhi, fun t ht ↦ (hbw t ht).1, fun t ht ↦ (hbw t ht).2.1, fun t ht ↦
    (hbw t ht).2.2,
    ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heta : Continuous d.pd.pr.eta :=
      (ReadoutAlong.profileFacts_protocolData (CS := d.W.CS) hst.hP d.N1 d.k).eta_smooth.continuous
    refine Along.continuousOn_ustar hx heta (Fin.last d.j) (fun k _ s hs ↦ ?_) (fun s hs ↦ ?_) ?_
      (fun s hs ↦ (hapos s hs).ne')
    · exact ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs k).1)
    · intro h0
      have h := (hx.mem s hs (Fin.last d.j)).2.1
      rw [h0, norm_zero] at h
      exact absurd h (not_lt.2 hth.len)
    · rw [NTopG_eq]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
        (clockLaw_of d hst hC)
      exact (lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1).ne'
  · unfold usLoG
    exact GrowthReadings.le_ustar_of_windows d.pd.pr.eta _ t (x t) (Fin.last d.j) (aHiG d) (bLoG d)
      (bLoG_nonneg d hst hC) (hapos t ht) (hhi t ht) (hbw t ht).2.1
  · unfold usHiG
    exact GrowthReadings.ustar_le_of_windows d.pd.pr.eta _ t (x t) (Fin.last d.j) (aLoG d) (bHiG d)
      haLo (hlo t ht) (hbw t ht).1.le (hbw t ht).2.2

/-- In standing with the value facts, a growth solution from the planted state that stays in the
recovered growth boxes satisfies the step G windows. -/
theorem growthWindows_of_values (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hrec : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InRecovered (x t)) : GrowthWindows d c x :=
  growthWindows_of_facts d hst hv ⟨hx, hx0, fun t ht ↦ gAssumed_of_gRecovered d hst (hrec t ht)⟩
    (fun t ht ↦ growthRecAt_of_recovered d hst (hrec t ht))

/-- The log rate `(b'/b - a'/a) / 2` of the growing-mode slope `ustar = sqrt (b / a)` of the newest
layer. -/
@[expose] def ellG (d : LeafData) (x : ℝ → StageState (d.j + 1)) (t : ℝ) : ℝ :=
  (deriv (fun s ↦ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)) t /
      Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) -
    deriv (fun s ↦ Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
      (Fin.last d.j)) t /
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) / 2

/-- In standing, the step `eta` is differentiable everywhere. -/
private theorem eta_hasDerivAt (d : LeafData) (hst : GenStanding d) (y : ℝ) :
    HasDerivAt d.pd.pr.eta (deriv d.pd.pr.eta y) y := by
  have h := (ReadoutAlong.profileFacts_protocolData (CS := d.W.CS) hst.hP d.N1 d.k).eta_smooth
  exact ((h.differentiable (by simp)).differentiableAt).hasDerivAt

/-- Along a growth run with the recovered bands, `ustar` of the newest layer has derivative
`ustar · ellG`. -/
theorem ustar_deriv_of_facts (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      HasDerivAt (fun s ↦ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
        (Fin.last d.j))
        (Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) * ellG d x t) t := by
  have ⟨hx, _, _⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hW := growthWindows_of_facts d hst hv hrun hF
  intro t ht
  have htI := Ioo_subset_Icc_self ht
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≠ 0 := by
    intro h0
    have h := (hx.mem t htI (Fin.last d.j)).2.1
    rw [h0, norm_zero] at h
    exact absurd h (not_lt.2 hth.len)
  have hζ2 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 1 ≠ 0 :=
    (lt_of_le_of_lt hth.z2 ((hx.mem t htI (Fin.last d.j)).2.2 (by simp))).ne'
  have hN : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≠ 0 := by
    rw [NTopG_eq]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
      (clockLaw_of d hst hst.hCdef)
    exact (lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1).ne'
  have hG := Along.hasDerivAt_Gbelow hx (eta_hasDerivAt d hst) ht ((Fin.last d.j).val + 1)
    (fun i _ ↦ ne_of_gt (lt_of_le_of_lt hth.det (hx.mem t htI i).1))
  have ha := Along.hasDerivAt_acoef hx ht (Fin.last d.j) hζ hN hG
  have hb := Along.hasDerivAt_bcoef hx ht (Fin.last d.j) hζ2
  have h := Along.hasDerivAt_ustar_of (Fin.last d.j) ha hb
    (lt_of_lt_of_le (aLoG_pos d hst hst.hCdef) (hW.acoef_lo t htI)) (hW.bcoef_pos t htI)
  refine h.congr_deriv ?_
  unfold ellG
  rw [ha.deriv, hb.deriv]

/-- In standing, the chart budget holds. -/
theorem chartBudgetG_of_standing (d : LeafData) (hst : GenStanding d) : ChartBudget d :=
  chartBudget_ofLetters d hst (growthValues_ofLetters d hst.hcGeq).vthOldLoA
    (growthValues_ofLetters d hst.hcGeq).vthOldHiA (growthValues_ofLetters d hst.hcGeq).phiPrevA
    hst.hCdef

/-- In standing, the sign facts `VthTopSigns` hold. -/
theorem vthTopSignsG_of_standing (d : LeafData) (hst : GenStanding d) : VthTopSigns d :=
  vthTopSigns_ofLetters d hst (growthValues_ofLetters d hst.hcGeq).vthTopLoA
    (growthValues_ofLetters d hst.hcGeq).vthTopHiR
    (by rw [(growthValues_ofLetters d hst.hcGeq).vthTopLoR])
    (growthValues_ofLetters d hst.hcGeq).OmOldLoA (growthValues_ofLetters d hst.hcGeq).phiTopR1
    (growthValues_ofLetters d hst.hcGeq).phiTopR2 (growthValues_ofLetters d hst.hcGeq).vthTopHiA
    (growthValues_ofLetters d hst.hcGeq).vthOldHiA hst.hCdef

/-- In standing, a growth solution from the planted state that stays in the recovered growth boxes
satisfies the step G windows. -/
theorem growthWindows_of_standing (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hrec : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InRecovered (x t)) : GrowthWindows d c x :=
  growthWindows_of_values d hst (growthValues_ofLetters d hst.hcGeq) hx hx0 hrec

/-- The cap on the feedback of the older layers felt by the newest layer through `bcoef`. -/
@[expose] def fbCapG (d : LeafData) : ℝ :=
  ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
    d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
      ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos (sAngG d))
    else 0

/-- The rate `rbG`: `fbCapG` divided by `sin` of the lowest top tilt, a bound on `|b'| / b`. -/
@[expose]
def rbG (d : LeafData) : ℝ := fbCapG d / Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d)

/-- Along a growth run with the recovered bands, `|d bcoef / dt| ≤ rbG · bcoef` for the newest
layer. -/
theorem bcoef_rate_of (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      |deriv (fun s ↦ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j)) t| ≤
        rbG d * Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
  have ⟨hx, _, hass⟩ := hrun
  have hj := hst.one_le
  have hεs := hst.hεs
  have hC := hst.hCdef
  have hcb : ChartBudget d := chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hC
  have hb : VthTopSigns d := vthTopSigns_ofLetters d hst hv.vthTopLoA hv.vthTopHiR
    (by rw [hv.vthTopLoR]) hv.OmOldLoA hv.phiTopR1 hv.phiTopR2 hv.vthTopHiA hv.vthOldHiA hC
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  intro t ht
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨hT2, hP2, hall⟩ := run_charts_of d hst hcb hrun t htI
  have hφprev : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := by
    have h := (hF t htI).phiPrev
    have h' : -(d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi) ≤
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ∧
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ≤
        d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := h
    rw [hv.phiPrevR, zero_mul, neg_zero] at h'
    exact le_antisymm h'.2 h'.1
  have hΩprev : (x t).Omega ⟨d.j - 1, by omega⟩ = 0 := omPrev_eq_zero_of_rec d hv (hF t htI)
  have hϑ := relTilt_top_mem_of_rec d hv.vthTopLoR hv.vthTopHiR (hF t htI)
  have hφtop : tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    unfold relTilt
    rw [dite_eq_right (by simp; omega)]
    have hidx : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩
      := Fin.ext (by simp)
    rw [hidx]
    have hprev' : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := hφprev
    rw [hprev', sub_zero]
  have hcos0 : 0 < Real.cos (sAngG d) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hcos : Real.cos (sAngG d) ≤ Real.cos (tiltChart (Readout.stageSetup d.pd d.j).P (x t)
    (Fin.last d.j)) := by
    rw [hφtop]
    apply Real.cos_le_cos_of_nonneg_of_le_pi _ (by linarith [hs.2, Real.pi_pos]) hϑ.2
    nlinarith [hϑ.1, hs.1, hKεs]
  have hΔ := GrowthReadings.abs_feedbackIdx_top_sub_prev_le d.pd.pr.eta
    (Readout.stageSetup d.pd d.j).P t
    (x t) hj (Ωhi := fun kk ↦ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk)
    (Φ := fun kk ↦ oldTiltSum d.cG d.pd d.j kk) (Θ := fun kk ↦ oldTiltSum d.cG d.pd d.j kk)
    (ϑhi := sAngG d) (c0 := Real.cos (sAngG d)) hT2 hP2
    (fun k hk ↦ hall k (Fin.lt_def.2 (by simp; omega))) hφprev hΩprev hcos0 hcos
    (fun k _ ↦ by
      unfold Readings.ramp
      change 0 ≤ d.P.eta _ ∧ d.P.eta _ ≤ 1
      exact eta_mem_unit hst.hP _)
    (fun k hk ↦ by
      have hmem := BootBReadback.specOmOld_mem d.cG d.pd d.j (i := k.val) hk
      have hw := assumed_of_mem d hj (hass t htI) hmem
      have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
      have hw' : d.cG.box.OmOldLoA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ≤ (x t).Omega k ∧
          (x t).Omega k ≤ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k := by
        have := hw; simp only [specOmOld, boxOmegaOld, hidx] at this; exact this
      have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := by
        change 0 < Readout.sigma d.pd k.val
        have h := hst.hH.sigma_pos (k.val + 1) (by omega)
        dsimp only [LeafData.S] at h
        rw [Bridge.readout_sigma_succ] at h
        exact h
      have h0 : 0 ≤ (x t).Omega k := le_trans (mul_nonneg hb.OmOldLoA_nonneg hσ.le) hw'.1
      rw [abs_of_nonneg h0]; exact hw'.2)
    (fun k hk ↦ by
      have hθ := thetaIdx_prev_window_of d hst hcb (hass t htI) k (by change k.val ≤ d.j - 1; omega)
      have hφk : tiltChart (Readout.stageSetup d.pd d.j).P (x t) k =
          -(thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (prevIdx d.j)) := by
        change _ = -(tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, _⟩ - tiltChart _
          (x t) k)
        have hprev' : tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0
          := hφprev
        rw [hprev']; ring
      rw [hφk, Real.sin_neg, abs_neg]
      exact Real.abs_sin_le_abs.trans hθ.2)
    (fun k hk ↦ (thetaIdx_prev_window_of d hst hcb (hass t htI) k
      (by change k.val ≤ d.j - 1; omega)).2)
    (fun k _ ↦ by
      have hadd := thetaIdx_add (Readout.stageSetup d.pd d.j).P (x t) k ⟨d.j - 1, by omega⟩
        (Fin.last d.j)
      have hrel : relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
          thetaIdx (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ (Fin.last d.j) := by
        rw [relTilt_eq_thetaIdx _ _ (Fin.last d.j) (by simp; omega)]; congr 1
      rw [← hadd, ← hrel, add_sub_cancel_left, abs_of_nonneg (by nlinarith [hϑ.1, hs.1, hKεs])]
      exact hϑ.2)
  have hbd := GrowthReadings.hasDerivAt_bcoef_top_growth hx hj ht hT2.ne'
  rw [hbd.deriv]
  have hsin : Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) ≤
      Real.sin (tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    rw [hφtop]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ hϑ.1
    · nlinarith [hs.1, hKεs]
    · linarith [hϑ.2, hs.2]
  have hsinpos : 0 < Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, hKεs]) (by linarith)
  have hfb : fbCapG d = ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
      d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
        ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos (sAngG d))
      else 0 := rfl
  unfold rbG
  exact GrowthReadings.abs_bcoef_rate_le (Readout.stageSetup d.pd d.j).P (x t)
    (by rw [NTopG_eq]; exact hN.le) hT2 hsinpos hsin (hfb ▸ hΔ)

/-- The cap on the rate of `rho` of the newest layer. -/
@[expose] def rhoCapG (d : LeafData) : ℝ :=
  ∑ k : Fin (d.j + 1), if k < Fin.last d.j then 1 * OmCapG d k * ThTopG d k else 0

/-- The cap on the rate of the effective gradient on the newest layer, given rate bounds `αcap` for
the older amplitudes. -/
@[expose] def GcapG (d : LeafData) (αcap : Fin (d.j + 1) → ℝ) : ℝ :=
  |d.P.A0| * ScapG d + ∑ k : Fin (d.j + 1), if k < Fin.last d.j then
    AcapG d k * (0 * ThTopG d k + αcap k * ThTopG d k + DcapG d k) else 0

/-- The rate `raG`: `GcapG` over the gradient floor plus `rhoCapG`, a bound on `|a'| / a`. -/
@[expose] def raG (d : LeafData) (αcap : Fin (d.j + 1) → ℝ) : ℝ :=
  GcapG d αcap / (gNumG d - |d.P.A0|) + rhoCapG d

end RecoverGTop
end StageAux
end Skeleton
end AffineCore
