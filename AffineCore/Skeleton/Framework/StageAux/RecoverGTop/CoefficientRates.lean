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
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows
import CAS.ExactTactic

/-!
# Rates of the growth coefficients

We bound the logarithmic time derivative of `acoef` of the newest layer by the rate `raG`
(`acoef_rate_of`) and bound the rates `raG` and `rbG` by the letter `kLogCoef` (`raG_add_rbG_le`,
`raG_le_kLogCoef`, `rbG_le_kLogCoef`). The log rate `ellG` of `ustar` is at most `μ · acoef · ustar`
when the rates are small (`ell_le_mu_of_facts`), and along a run in the assumed growth boxes the
recovered bands and the step G windows hold (`growthWindows_of_assumed`). The coefficient windows
and the rate definitions are in
`AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows`.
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

/-- Below the newest layer every frozen scale `σ_k` is positive. -/
private theorem acoef_rate_of_sigPos (d : LeafData) (hst : GenStanding d) :
    ∀ kk : Fin (d.j + 1), kk.val < d.j → 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
  intro kk hkk; change 0 < Readout.sigma d.pd kk.val
  have h := hst.hH.sigma_pos (kk.val + 1) (by omega)
  dsimp only [LeafData.S] at h
  rw [Bridge.readout_sigma_succ] at h
  exact h

/-- In the assumed growth boxes with the recovered bands, every older vorticity `Ω_k` lies in
`[0, OmCapG d k]`. -/
private theorem acoef_rate_of_omegaCap (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    (hb : VthTopSigns d) {y : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed y) (hFy : GrowthRecAt d y) :
    ∀ k : Fin (d.j + 1), k < Fin.last d.j → 0 ≤ y.Omega k ∧ y.Omega k ≤ OmCapG d k := by
  have hj := hst.one_le
  have hσpos := acoef_rate_of_sigPos d hst
  have hΩprev : y.Omega ⟨d.j - 1, by omega⟩ = 0 := omPrev_eq_zero_of_rec d hv hFy
  intro k hk
  have hkv := Fin.lt_def.1 hk; simp only [Fin.val_last] at hkv
  unfold OmCapG
  rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
  · rw [ite_eq_left hlt]
    have hw := assumed_of_mem d hj hass
      (BootBReadback.specOmOld_mem d.cG d.pd d.j (i := k.val) hlt)
    have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
    have hw' : d.cG.box.OmOldLoA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ≤ y.Omega k ∧
        y.Omega k ≤ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig k := by
      have := hw; simp only [specOmOld, boxOmegaOld, hidx] at this; exact this
    exact ⟨le_trans (mul_nonneg hb.OmOldLoA_nonneg (hσpos k (by omega)).le) hw'.1, hw'.2⟩
  · rw [ite_eq_right (by omega)]
    have hkeq : k = ⟨d.j - 1, by omega⟩ := Fin.ext (by change k.val = d.j - 1; omega)
    rw [hkeq, hΩprev]; exact ⟨le_rfl, le_rfl⟩

/-- In the assumed growth boxes with the recovered bands, the angle from each older layer to
the newest is at most `ThTopG d k` in absolute value. -/
private theorem acoef_rate_of_thetaTop (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    (hcb : ChartBudget d) (hb : VthTopSigns d) {y : StageState (d.j + 1)}
    (hass : ((recordOf d).gBoxes d.pd d.j).InAssumed y) (hFy : GrowthRecAt d y) :
    ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      |thetaIdx (Readout.stageSetup d.pd d.j).P y k (Fin.last d.j)| ≤ ThTopG d k := by
  have hj := hst.one_le
  have hϑ := relTilt_top_mem_of_rec d hv.vthTopLoR hv.vthTopHiR hFy
  have hθprev : thetaIdx (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) := by
    rw [relTilt_eq_thetaIdx _ _ (Fin.last d.j) (by simp; omega)]; congr 1
  intro k hk
  have hkv := Fin.lt_def.1 hk; simp only [Fin.val_last] at hkv
  obtain ⟨hθ0, _⟩ := thetaIdx_top_window_of d hst hcb hb hass k hk
  rw [abs_of_nonneg hθ0]
  unfold ThTopG
  have hadd := thetaIdx_add (Readout.stageSetup d.pd d.j).P y k ⟨d.j - 1, by omega⟩
    (Fin.last d.j)
  rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
  · rw [ite_eq_left hlt, ← hadd, hθprev]
    have hθ := thetaIdx_prev_window_of d hst hcb hass k (by change k.val ≤ d.j - 1; omega)
    have := (abs_le.1 hθ.2).2
    have hpe : thetaIdx (Readout.stageSetup d.pd d.j).P y k (prevIdx d.j) =
        thetaIdx (Readout.stageSetup d.pd d.j).P y k ⟨d.j - 1, by omega⟩ := rfl
    linarith only [this, hpe, hϑ.2, hadd]
  · rw [ite_eq_right (by omega)]
    have hkeq : k = ⟨d.j - 1, by omega⟩ := Fin.ext (by change k.val = d.j - 1; omega)
    have hk' : thetaIdx (Readout.stageSetup d.pd d.j).P y k (Fin.last d.j) =
        thetaIdx (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ (Fin.last d.j) :=
      congrArg (fun kk ↦ thetaIdx (Readout.stageSetup d.pd d.j).P y kk (Fin.last d.j)) hkeq
    rw [hk', hθprev]; exact hϑ.2

/-- With the recovered bands, every older gradient amplitude `A_k` lies in
`[0, AcapG d k]`. -/
private theorem acoef_rate_of_ampCap (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {y : StageState (d.j + 1)} (hFy : GrowthRecAt d y) :
    ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      0 ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P y k ∧
      Readings.Aamp (Readout.stageSetup d.pd d.j).P y k ≤ AcapG d k := by
  have hεs := hst.hεs
  have hσpos := acoef_rate_of_sigPos d hst
  intro k hk
  have hkv := Fin.lt_def.1 hk; simp only [Fin.val_last] at hkv
  have hσk := hσpos k (by omega)
  set aTol := (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d) with haTol
  have hrat : 1 - aTol ≤ Readings.Aamp (Readout.stageSetup d.pd d.j).P y k /
        (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2 ∧
      Readings.Aamp (Readout.stageSetup d.pd d.j).P y k /
        (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2 ≤ 1 + aTol := by
    have hTolOld : 2 * (d.L.kAmpHold * d.epsS) ≤ aTol := by
      rw [haTol]; have := aPrevTolG_nonneg d hst; linarith only [this]
    have hTolPrev : aPrevTolG d ≤ aTol := by
      rw [haTol]; have := mul_pos hst.hL.kAmpHold_pos hεs; linarith only [this]
    rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
    · have h := hFy.aOld k.val hlt
      have hidx : layerIdx d.j k.val = k := Fin.ext (layerIdx_val (by omega))
      have h' : 1 - d.cG.box.aOldA ≤
          ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig y
            (layerIdx d.j k.val) ∧
          ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig y
            (layerIdx d.j k.val) ≤ 1 + d.cG.box.aOldA := h
      rw [hidx] at h'
      unfold ampRatio at h'
      rw [hv.aOldA] at h'
      exact ⟨by linarith only [h'.1, hTolOld], by linarith only [h'.2, hTolOld]⟩
    · have hkeq : k = prevIdx d.j := Fin.ext (by change k.val = d.j - 1; omega)
      have h := hFy.aPrev
      have h' : 1 - d.cG.box.aPrevR ≤
          ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig y
            (prevIdx d.j) ∧
          ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig y
            (prevIdx d.j) ≤ 1 + d.cG.box.aPrevR := h
      unfold ampRatio at h'
      rw [hv.aPrevR, ← hkeq] at h'
      exact ⟨by linarith only [h'.1, hTolPrev], by linarith only [h'.2, hTolPrev]⟩
  have hσ2 : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k ^ 2 := by positivity
  rw [le_div_iff₀ hσ2, div_le_iff₀ hσ2] at hrat
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have hTol1 : aTol ≤ 1 := by
    rw [haTol]
    have h1 := hst.hsmall.ampHold_eps
    have h2 := aPrevTolG_le_half d hst
    linarith only [h1, h2, hε4]
  unfold AcapG
  exact ⟨le_trans (mul_nonneg (by linarith only [hTol1]) hσ2.le) hrat.1, hrat.2⟩

/-- With the recovered bands, the amplitude of the layer below the newest is at least
`(1 - aPrevTolG d) σ_j^2`. -/
private theorem acoef_rate_of_ampPrev (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {y : StageState (d.j + 1)} (hFy : GrowthRecAt d y) :
    (1 - aPrevTolG d) * sigJ d ^ 2 ≤
      Readings.Aamp (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ := by
  have hj := hst.one_le
  have h := (hFy.aPrev).1
  have h' : 1 - d.cG.box.aPrevR ≤
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig y
        (prevIdx d.j) := h
  unfold ampRatio at h'
  have hσj : 0 < sigJ d := by
    have := hst.hH.sigma_pos d.j (by omega); dsimp only [LeafData.S] at this; exact this
  rw [sigJ_eq d hj, hv.aPrevR, le_div_iff₀ (by positivity)] at h'
  exact h'

/-- Two tilt charts differ by at most `π`, since both are arcsines. -/
private theorem acoef_rate_of_tiltChart_sub (d : LeafData) (y : StageState (d.j + 1))
    (k l : Fin (d.j + 1)) :
    |tiltChart (Readout.stageSetup d.pd d.j).P y k - tiltChart (Readout.stageSetup d.pd d.j).P y l|
      ≤ Real.pi := by
  unfold tiltChart
  have h1 := Real.arcsin_le_pi_div_two (Readings.ehat (Readout.stageSetup d.pd d.j).P y k 0)
  have h2 := Real.neg_pi_div_two_le_arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P
    y k 0)
  have h3 := Real.arcsin_le_pi_div_two (Readings.ehat (Readout.stageSetup d.pd d.j).P y l 0)
  have h4 := Real.neg_pi_div_two_le_arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P
    y l 0)
  rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]

/-- Along a growth run with the recovered bands and the older rates, `|d acoef / dt| ≤ raG · acoef`
for the newest layer. -/
theorem acoef_rate_of (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t))
    {αcap : Fin (d.j + 1) → ℝ} {t : ℝ} (ht : t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c)
    (hR : OldLayerRatesAt d x αcap t) :
    |deriv (fun s ↦ Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
      (Fin.last d.j)) t| ≤
      raG d αcap * Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
        (Fin.last d.j) := by
  have ⟨hx, _, hass⟩ := hrun
  have hj := hst.one_le
  have hεs := hst.hεs
  have hth := hst.thNonneg
  have hC := hst.hCdef
  have hcb : ChartBudget d := chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hC
  have hb : VthTopSigns d := vthTopSigns_ofLetters d hst hv.vthTopLoA hv.vthTopHiR
    (by rw [hv.vthTopLoR]) hv.OmOldLoA hv.phiTopR1 hv.phiTopR2 hv.vthTopHiA hv.vthOldHiA hC
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith only [this, hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hs := s_top_window d hst
  rw [sAngG_eq] at hs
  obtain ⟨hS1, _, _, _, _, _, _, _, _, _, _, _, _, _, hS15⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨hT2, hP2, hall⟩ := run_charts_of d hst hcb hrun t htI
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≠ 0 := fun h ↦ by
    rw [h] at hT2; exact lt_irrefl _ hT2
  have hΩprev : (x t).Omega ⟨d.j - 1, by omega⟩ = 0 := omPrev_eq_zero_of_rec d hv (hF t htI)
  have hϑ := relTilt_top_mem_of_rec d hv.vthTopLoR hv.vthTopHiR (hF t htI)
  have hϑ0 : 0 ≤ relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) :=
    le_trans (mul_nonneg (by linarith only [hKεs]) hs.1.le) hϑ.1
  have hθprev : thetaIdx (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    rw [relTilt_eq_thetaIdx _ _ (Fin.last d.j) (by simp; omega)]; congr 1
  have hΩcap := acoef_rate_of_omegaCap d hst hv hb (hass t htI) (hF t htI)
  have hΘtop := acoef_rate_of_thetaTop d hst hv hcb hb (hass t htI) (hF t htI)
  have hwcap : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k ∧
      Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k ≤ 1 := fun k _ ↦ by
    unfold Readings.ramp
    change 0 ≤ d.P.eta _ ∧ d.P.eta _ ≤ 1
    exact eta_mem_unit hst.hP _
  have hwabs : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      |Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k| ≤ 1 := fun k hk ↦ by grind
  have hSgTop : |Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
    (Fin.last d.j)| ≤ ScapG d :=
    SigmaIdx_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) hT2 hall hwabs
      (fun k hk ↦ by rw [abs_of_nonneg (hΩcap k hk).1]; exact (hΩcap k hk).2) hΘtop
  have hSk : ∀ k : Fin (d.j + 1), k < Fin.last d.j → k.val < d.j - 1 →
      |Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k| ≤ SkCapG d k := by
    intro k hk _
    unfold SkCapG
    refine SigmaIdx_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k (hall k hk)
      (fun l hl ↦ hall l (hl.trans hk)) (fun l hl ↦ hwabs l (hl.trans hk))
      (fun l hl ↦ by rw [abs_of_nonneg (hΩcap l (hl.trans hk)).1]; exact (hΩcap l (hl.trans hk)).2)
      (fun l _ ↦ ?_)
    exact acoef_rate_of_tiltChart_sub d (x t) k l
  have hEeq : Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) -
      Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) ⟨d.j - 1, by omega⟩ =
      GrowthExact.ErelTilt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) := by
    rw [GrowthExact.SigmaIdx_last_sub_prev d.pd.pr.eta _ t (x t) hj, hΩprev]
    unfold GrowthExact.ErelTilt
    simp
  have hE := GrowthExact.ErelTilt_window d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) hj
    (Θ := fun kk ↦ oldTiltSum d.cG d.pd d.j kk)
    (Ωhi := fun kk ↦ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk) (ϑhi
      := sAngG d)
    (fun kk hkk ↦ hall kk (Fin.lt_def.2 (by simp; omega))) hT2 hP2
    (fun kk hkk ↦ by
      have h := thetaIdx_prev_window_of d hst hcb (hass t htI) kk
          (by change kk.val ≤ d.j - 1; omega)
      exact ⟨h.1, (le_abs_self _).trans h.2⟩)
    ⟨hϑ0, hϑ.2⟩
    (fun kk hkk ↦ by
      have h := hb.chart_top kk hkk
      rw [hv.vthTopHiA, sAngG_eq] at h
      nlinarith only [h, hst.hW.Cvth_gt, hs.1])
    (fun kk hkk ↦ hwcap kk (Fin.lt_def.2 (by simp; omega)))
    (fun kk hkk ↦ by
      have h := hΩcap kk (Fin.lt_def.2 (by simp; omega))
      unfold OmCapG at h; rw [ite_eq_left hkk] at h; exact h)
  have hD : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      |Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k -
        Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j)| ≤ DcapG d k := by
    intro k hk
    have hkv := Fin.lt_def.1 hk; simp only [Fin.val_last] at hkv
    unfold DcapG
    rcases Nat.lt_or_ge k.val (d.j - 1) with hlt | hge
    · rw [ite_eq_left hlt]
      exact (abs_sub _ _).trans (add_le_add (hSk k hk hlt) hSgTop)
    · rw [ite_eq_right (by omega)]
      have hkeq : k = ⟨d.j - 1, by omega⟩ := Fin.ext (by change k.val = d.j - 1; omega)
      have hk' : Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k =
          Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) ⟨d.j - 1,
            by omega⟩ :=
        congrArg (fun kk ↦ Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
          (x t) kk) hkeq
      rw [hk', abs_sub_comm, hEeq, abs_of_nonneg hE.1]
      exact hE.2
  have hAcap := acoef_rate_of_ampCap d hst hv (hF t htI)
  have hAd : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
      HasDerivAt (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k)
        (deriv (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k) t) t := by
    intro k hk
    have hζk : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k ≠ 0 := fun h ↦ by
      have := hall k hk; rw [h] at this; exact lt_irrefl _ this
    exact (Along.hasDerivAt_Aamp hx ht k hζk).differentiableAt.hasDerivAt
  have hG := GrowthReadings.hasDerivAt_calGState hx ht (Fin.last d.j) hT2 hall
    (A' := fun k ↦ deriv (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k) t)
    (w' := fun _ ↦ 0) hAd (fun k hk ↦ hR.ramp_flat k hk)
  have hA0eq : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
    Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hGb := GrowthReadings.abs_calGState_deriv_le' d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
    (x t)
    (Fin.last d.j) (ω := fun _ ↦ 0) (α := αcap) (Acap := AcapG d) (Θc := ThTopG d) (Dcap
      := DcapG d)
    (Si := ScapG d) (A' := fun k ↦ deriv (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P
      (x s) k) t)
    (w' := fun _ ↦ 0) hSgTop hD
    (fun k hk ↦ by
      change |Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j))| ≤
          ThTopG d k
      exact Real.abs_sin_le_abs.trans (hΘtop k hk))
    hAcap hR.αcap_nonneg hR.amp_rate hwcap (fun k _ ↦ by simp)
  have hGb' : |_| ≤ GcapG d αcap := hGb.trans (le_of_eq (by unfold GcapG; rw [hA0eq]))
  have hwprev := growth_ramp_prev_one d hst htI.1
  have hAprev := acoef_rate_of_ampPrev d hst hv (hF t htI)
  have hsinlo : Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) ≤
      Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ hϑ.1
    · have h0 : (0 : ℝ) ≤ (1 - d.L.kGrowthDrift * d.epsS) * sAngG d :=
        mul_nonneg (by linarith only [hKεs]) hs.1.le
      linarith only [h0, Real.pi_pos]
    · linarith only [hϑ.2, hs.2]
  have hsin0 : 0 ≤ Real.sin ((1 - d.L.kGrowthDrift * d.epsS) * sAngG d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith only [hKεs]) hs.1.le)
      (by nlinarith only [hs.2, hK0, Real.pi_pos, hs.1])
  have hA0' : 0 ≤ 1 - aPrevTolG d := by
    have := aPrevTolG_le_half d hst; linarith only [this]
  have hterm := GrowthReadings.term_sub_abs_base_le_calGState d.pd.pr.eta
      (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ⟨d.j - 1, by omega⟩
      (Fin.lt_def.2 (by simp; omega)) (fun k hk ↦ by
        obtain ⟨hθ0, hθ1⟩ := thetaIdx_top_window_of d hst hcb hb (hass t htI) k hk
        have hsin : 0 ≤ Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k
          (Fin.last d.j)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith only [hθ1, Real.pi_pos])
        change 0 ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k *
          Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k *
          Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) k (Fin.last d.j))
        exact mul_nonneg (mul_nonneg (hwcap k hk).1 (hAcap k hk).1) hsin)
  rw [hA0eq] at hterm
  have hpterm : gNumG d ≤ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t ⟨d.j - 1,
    by omega⟩ *
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ *
      Real.sin (thetaIdx (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ (Fin.last d.j))
        := by
    rw [hwprev, one_mul, hθprev]
    unfold gNumG
    exact mul_le_mul hAprev hsinlo hsin0 (le_trans (by positivity) hAprev)
  have hGlo : gNumG d - |d.P.A0| ≤
      GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) :=
    le_trans (sub_le_sub_right hpterm _) hterm
  have hGlo0 : 0 < gNumG d - |d.P.A0| := by have := A0_lt_gNumG d hst hC; linarith only [this]
  have hdet : ∀ k : Fin (d.j + 1), k ≤ Fin.last d.j → ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M k) ≠ 0 := fun k _ s hs ↦ ne_of_gt (lt_of_le_of_lt hth.det
        (hx.mem s hs k).1)
  have hN' : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≠ 0
    := by rw [NTopG_eq]; exact hN.ne'
  have hadv := GrowthReadings.hasDerivAt_acoef_via_calG hx ht (Fin.last d.j) hdet hT2 hall hN' hG
  rw [hadv.deriv]
  have haeq := GrowthReadings.acoef_eq_calGState_div d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
    (x t)
    (Fin.last d.j) hT2 hall
  have hρ : |(-(inner ℝ (Readings.Dbelow d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
        (StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P t (x t))
          ((Fin.last d.j).val + 1)
        (Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)))
        (Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))) /
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖) /
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖| ≤ rhoCapG d := by
    rw [GrowthReadings.norm_logDeriv_eq_rhoSum hx ht (Fin.last d.j) hζ, abs_neg]
    unfold rhoCapG
    exact abs_rhoSum_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) hT2 hall
      hwabs (fun k hk ↦ by rw [abs_of_nonneg (hΩcap k hk).1]; exact (hΩcap k hk).2) hΘtop
  unfold raG
  exact GrowthReadings.abs_acoef_deriv_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
    (Fin.last d.j) (by rw [NTopG_eq]; exact hN) hζ haeq hGlo0 hGlo hGb' hρ

/-- Along a growth run, the log rate `ellG` of `ustar` is at most `μ · acoef · ustar` when the
coefficient rates are small enough. -/
theorem ell_le_mu_of_facts (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t))
    {αcap : Fin (d.j + 1) → ℝ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : (raG d αcap + rbG d) / 2 ≤ μ * Real.sqrt (aLoG d * bLoG d))
    {t : ℝ} (ht : t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c) (hR : OldLayerRatesAt d x αcap t) :
    |ellG d x t| ≤ μ * (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j) *
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) := by
  have hW := growthWindows_of_facts d hst hv hrun hF
  have htI := Ioo_subset_Icc_self ht
  have haLo := aLoG_pos d hst hst.hCdef
  have ha := lt_of_lt_of_le haLo (hW.acoef_lo t htI)
  have hb := hW.bcoef_pos t htI
  have hra := acoef_rate_of d hst hv hrun hF ht hR
  have hrb := bcoef_rate_of d hst hv hrun hF t ht
  have hell : |ellG d x t| ≤ (raG d αcap + rbG d) / 2 := by
    unfold ellG
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : |deriv (fun s ↦ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x s)
      (Fin.last d.j)) t /
        Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)| ≤ rbG d := by
      rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact hrb
    have h2 : |deriv (fun s ↦ Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s)
        (Fin.last d.j)) t / Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j)|
        ≤ raG d αcap := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hra
    have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
    linarith only [h3]
  refine hell.trans (hμ.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hμ0
  have hau : Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) =
      Real.sqrt (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
    unfold Readings.ustar
    have hab : Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ^ 2 *
          (Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) /
            Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) := by
      grind
    rw [hab, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  rw [hau]
  exact Real.sqrt_le_sqrt (mul_le_mul (hW.acoef_lo t htI) (hW.bcoef_lo t htI)
    (bLoG_nonneg d hst hst.hCdef)
    (haLo.le.trans (hW.acoef_lo t htI)))

/-- In standing with the value facts, `fbCapG ≤ 10 CW Cvth^2 sAngG frakSG`. -/
private theorem fbCapG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    fbCapG d ≤ 10 * d.W.CW * d.W.Cvth ^ 2 * sAngG d * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, hS4, _, _, _, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ with hs
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hcos := cos_sAngG_ge d hst
  have hcos0 : 0 < Real.cos (sAngG d) := by linarith only [hcos]
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  unfold fbCapG
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        d.cG.box.OmOldHiA *
          (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
          ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos (sAngG d))
        else 0) = 0 := Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
    rw [hzero]
    have hσp : 0 < σ (d.j - 1) := hσpos (d.j - 1) (by omega)
    have hsj : 0 < s d.j := by
      have hj1' : d.j = 1 := by omega
      rw [hs, hj1']
      change 0 < stageTilt d.P 1 _ _ _
      unfold stageTilt
      rw [ite_eq_left le_rfl]
      exact hst.hP.sStar_pos
    unfold frakSG
    have : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * sAngG d * (s d.j * σ (d.j - 1)) :=
      mul_nonneg (mul_pos (mul_pos hCW (pow_pos (lt_trans zero_lt_one hCv) 2)) hsA0).le
        (mul_pos hsj hσp).le
    linarith only [this]
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
          ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos
            (sAngG d)) ≤
        (6 * d.W.CW * d.W.Cvth ^ 2 * sAngG d) * (σ (kk.val + 1) * s (kk.val + 2)) := by
    intro kk hkk
    obtain ⟨hΘ0, hΘ⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have hsk : 0 < s (kk.val + 2) ∧ s (kk.val + 2) ≤ d.epsS :=
      ⟨(hS3.1 (kk.val + 2) (by omega) (by omega)).1, (hS3.1 (kk.val + 2) (by omega) (by omega)).2.1⟩
    have hσk : 0 < σ (kk.val + 1) := hσpos (kk.val + 1) (by omega)
    rw [hv.OmOldHiA, hsigEq]
    have h1c : 1 - Real.cos (sAngG d) ≤ sAngG d ^ 2 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := sAngG d); linarith only [this]
    have h1c0 : 0 ≤ 1 - Real.cos (sAngG d) := by cas
    have hss : s (kk.val + 2) * sAngG d ≤ 1 / 16 := by nlinarith
    have hbr : sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d)) ≤
        (1 + d.W.Cvth / 12) * sAngG d := by
      have h2 : oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d)) ≤
          (5 / 2 * d.W.Cvth * s (kk.val + 2)) * (sAngG d ^ 2 / 2) :=
        mul_le_mul hΘ h1c h1c0 (by nlinarith only [hCv, hsk.1])
      have h3 : (5 / 2 * d.W.Cvth * s (kk.val + 2)) * (sAngG d ^ 2 / 2) ≤ d.W.Cvth / 12 * sAngG d
        := by
        have e : (5 / 2 * d.W.Cvth * s (kk.val + 2)) * (sAngG d ^ 2 / 2) =
            (5 / 4 * d.W.Cvth * sAngG d) * (s (kk.val + 2) * sAngG d) := by ring
        rw [e]
        have hp : 0 ≤ 5 / 4 * d.W.Cvth * sAngG d := by nlinarith only [hCv, hsA0]
        nlinarith only [mul_le_mul_of_nonneg_left hss hp, hCv, hsA0]
      linarith only [h2, h3]
    have hdiv : (sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos
      (sAngG d) ≤
        (1 + d.W.Cvth / 12) * sAngG d / (24 / 25) := by
      have hnum0 : 0 ≤ (1 + d.W.Cvth / 12) * sAngG d := by nlinarith only [hCv, hsA0]
      calc _ ≤ (1 + d.W.Cvth / 12) * sAngG d / Real.cos (sAngG d)
        := div_le_div_of_nonneg_right hbr hcos0.le
        _ ≤ (1 + d.W.Cvth / 12) * sAngG d / (24 / 25) := div_le_div_of_nonneg_left hnum0
          (by norm_num) hcos
    have hdiv0 : 0 ≤ (sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos
      (sAngG d) := by positivity
    have h2σ : 0 ≤ 2 * d.W.CW * σ (kk.val + 1) := (mul_pos (mul_pos two_pos hCW) hσk).le
    have hA : 2 * d.W.CW * σ (kk.val + 1) * oldTiltSum d.cG d.pd d.j kk ≤
        2 * d.W.CW * σ (kk.val + 1) * (5 / 2 * d.W.Cvth * s (kk.val + 2)) :=
      mul_le_mul_of_nonneg_left hΘ h2σ
    have h52 : 0 ≤ 5 / 2 * d.W.Cvth * s (kk.val + 2) := by nlinarith only [hCv, hsk.1]
    have hcomb := mul_le_mul hA hdiv hdiv0 (mul_nonneg h2σ h52)
    refine hcomb.trans ?_
    have hx0 : 0 ≤ σ (kk.val + 1) * s (kk.val + 2) * sAngG d :=
      (mul_pos (mul_pos hσk hsk.1) hsA0).le
    have e : 2 * d.W.CW * σ (kk.val + 1) * (5 / 2 * d.W.Cvth * s (kk.val + 2)) *
        ((1 + d.W.Cvth / 12) * sAngG d / (24 / 25)) =
        (125 / 24 * d.W.CW * d.W.Cvth * (1 + d.W.Cvth / 12)) * (σ (kk.val + 1) * s
          (kk.val + 2) * sAngG d) := by linarith
    rw [e]
    have hcoef : 125 / 24 * d.W.CW * d.W.Cvth * (1 + d.W.Cvth / 12) ≤ 6 * d.W.CW * d.W.Cvth ^ 2
      := by
      have : 1 + d.W.Cvth / 12 ≤ 13 / 12 * d.W.Cvth := by linarith only [hCv]
      nlinarith only [this, hCW, hCv, mul_pos hCW (lt_trans zero_lt_one hCv)]
    have := mul_le_mul_of_nonneg_right hcoef hx0
    linarith only [this]
  have hsum : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
      d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
        ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos (sAngG d))
      else 0) ≤
      (6 * d.W.CW * d.W.Cvth ^ 2 * sAngG d) * ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)
        := by
    have h1 : (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
      d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk * oldTiltSum d.cG d.pd d.j kk *
        ((sAngG d + oldTiltSum d.cG d.pd d.j kk * (1 - Real.cos (sAngG d))) / Real.cos (sAngG d))
      else 0) ≤ ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        (6 * d.W.CW * d.W.Cvth ^ 2 * sAngG d) * (σ (kk.val + 1) * s (kk.val + 2)) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (6 * d.W.CW * d.W.Cvth ^ 2 * sAngG d) * (σ (p + 1) * s
      (p + 2))),
      Finset.mul_sum]
  refine hsum.trans ?_
  have hM := mixed_sum_le hS9 hS10 hj2 (Nat.le_succ d.j) hεs.le
  have hM0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) :=
    Finset.sum_nonneg (fun p hp ↦ by
      have hp' := Finset.mem_range.1 hp
      exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  rw [hfr]
  have hss0 : 0 ≤ s d.j * σ (d.j - 1) :=
    (mul_pos (hS3.1 d.j hj2 (by omega)).1 (hσpos (d.j - 1) (by omega))).le
  have hM2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) ≤ 5 / 3 * (s d.j * σ (d.j - 1))
    := by nlinarith
  have hc0 : 0 ≤ 6 * d.W.CW * d.W.Cvth ^ 2 * sAngG d :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hCW) (pow_pos (lt_trans zero_lt_one hCv) 2)) hsA0).le
  have := mul_le_mul_of_nonneg_left hM2 hc0
  nlinarith only [this, hc0, hss0]

/-- In standing with the value facts, `rhoCapG ≤ 10 CW Cvth frakSG`. -/
private theorem rhoCapG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    rhoCapG d ≤ 10 * d.W.CW * d.W.Cvth * frakSG d := by
  have hCW : 0 < d.W.CW := by linarith only [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hre : rhoCapG d = ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
      2 * d.W.CW * (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) *
        (1 * oldTiltSum d.cG d.pd d.j k + sAngG d) else 0 := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    unfold OmCapG ThTopG
    by_cases hk : k.val < d.j - 1
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
          ite_eq_left (Fin.lt_def.2 (by simp; omega)), hv.OmOldHiA,
        ofStage_sig_eq_readout_sigma]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]; split_ifs <;> simp
  rw [hre]
  exact (sum_oldTiltSum_add_sAngG_le d hst hv (by positivity) zero_le_one (by norm_num)).trans_eq
      (by ring)

/-- In standing with the value facts, `rbG ≤ 21 CW Cvth^2 frakSG`. -/
private theorem rbG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    rbG d ≤ 21 * d.W.CW * d.W.Cvth ^ 2 * frakSG d := by
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith only [this, hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hfb := fbCapG_le d hst hv
  set y := (1 - d.L.kGrowthDrift * d.epsS) * sAngG d with hy
  have hy0 : 0 < y := mul_pos (by linarith only [hKεs]) hsA0
  have hy1 : y ≤ 1 / 4 := by nlinarith
  have hsin : 49 / 100 * sAngG d ≤ Real.sin y := by
    have h1 := Real.sin_gt_sub_cube hy0
    have h2 : y ^ 3 / 6 ≤ y / 96 := by
      have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith only [hy0, hy1]
      have hm := mul_le_mul_of_nonneg_left hy2 hy0.le
      have e3 : y ^ 3 = y * y ^ 2 := by ring
      rw [e3]; linarith only [hm]
    have h3 : (1 / 2) * sAngG d ≤ y := by rw [hy]; nlinarith only [hKεs, hsA0]
    linarith only [h1, h2, h3, hsA0]
  have hsinpos : 0 < Real.sin y := lt_of_lt_of_le (by nlinarith only [hsA0] :
    (0 : ℝ) < 49 / 100 * sAngG d) hsin
  have hfr0 : 0 ≤ frakSG d := by
    have h10 := rhoCapG_le d hst hv
    have hρ0 : 0 ≤ rhoCapG d := by
      unfold rhoCapG
      refine Finset.sum_nonneg (fun k _ ↦ ?_)
      split_ifs with hk
      · unfold OmCapG ThTopG
        have hs0 := hsA0.le
        split_ifs with hk2
        · obtain ⟨hΘ0, _⟩ := oldTiltSum_le_lin d hst hv k hk2
          have hσ : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).sig k := by
            change 0 ≤ Readout.sigma d.pd k.val
            have h := hst.hH.sigma_pos (k.val + 1) (by omega)
            dsimp only [LeafData.S] at h
            rw [Bridge.readout_sigma_succ] at h
            exact h.le
          rw [hv.OmOldHiA]
          have : 0 ≤ oldTiltSum d.cG d.pd d.j k + sAngG d := by linarith only [hΘ0, hs0]
          positivity
        · simp
      · exact le_rfl
    by_contra hneg
    push Not at hneg
    nlinarith only [h10, hρ0, hneg, hCW, hCv, mul_pos hCW (lt_trans zero_lt_one hCv)]
  unfold rbG
  rw [div_le_iff₀ hsinpos]
  calc fbCapG d ≤ 10 * d.W.CW * d.W.Cvth ^ 2 * sAngG d * frakSG d := hfb
    _ ≤ 21 * d.W.CW * d.W.Cvth ^ 2 * frakSG d * (49 / 100 * sAngG d) := by
        have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d * sAngG d := by positivity
        nlinarith only [h0]
    _ ≤ 21 * d.W.CW * d.W.Cvth ^ 2 * frakSG d * Real.sin y :=
        mul_le_mul_of_nonneg_left hsin (by positivity)

/-- In standing, `sqrt (aLoG bLoG) ≥ 9/100 sigJ sAngG`, the growth rate floor. -/
private theorem sqrt_aLoG_bLoG_ge (d : LeafData) (hst : GenStanding d) :
    9 / 100 * (sigJ d * sAngG d) ≤ Real.sqrt (aLoG d * bLoG d) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, _, _, _, hS7, _, hS9, hS10, _, _, _, hS14, hS15⟩ :=
    hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS7 hS9 hS10 hS14 hS15
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  have hKεs : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith only [this, hst.hL.kBlendDrift_pos, hεs]
  have hK0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hAεs : aPrevTolG d ≤ 1 / 2 := aPrevTolG_le_half d hst
  have hσ : 0 < sigJ d := by
    have := hst.hH.sigma_pos d.j (by omega); dsimp only [LeafData.S] at this; exact this
  have hA0 : d.P.A0 ≤ d.epsS * (sigJ d ^ 2 * sAngG d) := by
    have h := hS14.2.2.2.1 (d.j + 1) (by omega) le_rfl
    unfold sigJ sAngG
    simpa using h
  have hA0pos : 0 < d.P.A0 := lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0
  set y := (1 - d.L.kGrowthDrift * d.epsS) * sAngG d with hy
  have hy0 : 0 < y := mul_pos (by linarith only [hKεs]) hsA0
  have hy1 : y ≤ 1 / 4 := by nlinarith
  have hsin : 49 / 100 * sAngG d ≤ Real.sin y := by
    have h1 := Real.sin_gt_sub_cube hy0
    have h2 : y ^ 3 / 6 ≤ y / 96 := by
      have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith only [hy0, hy1]
      have hm := mul_le_mul_of_nonneg_left hy2 hy0.le
      have e3 : y ^ 3 = y * y ^ 2 := by ring
      rw [e3]; linarith only [hm]
    have h3 : (1 / 2) * sAngG d ≤ y := by rw [hy]; nlinarith only [hKεs, hsA0]
    linarith only [h1, h2, h3, hsA0]
  have hg : 49 / 200 * (sigJ d ^ 2 * sAngG d) ≤ gNumG d := by
    unfold gNumG
    have h0 : 0 ≤ sigJ d ^ 2 := sq_nonneg _
    have : (1 / 2) * (49 / 100 * sAngG d) ≤ (1 - aPrevTolG d) * Real.sin y :=
      mul_le_mul (by linarith only [hAεs]) hsin (by nlinarith only [hsA0]) (by linarith only [hAεs])
    nlinarith only [this, h0]
  have hnum : 7 / 100 * (sigJ d ^ 2 * sAngG d) ≤ gNumG d - |d.P.A0| := by
    rw [abs_of_pos hA0pos]
    have : d.epsS * (sigJ d ^ 2 * sAngG d) ≤ 1 / 6 * (sigJ d ^ 2 * sAngG d) := by
      have hεs6 : d.epsS ≤ 1 / 6 := by
        have h1 := hst.hsmall.theta0_eps
        have h2 := hst.hDom.kTheta0_dom
        have h3 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
        nlinarith only [h1, h2, h3, hεs]
      exact mul_le_mul_of_nonneg_right hεs6 (by positivity)
    have hX0 : 0 ≤ sigJ d ^ 2 * sAngG d := by positivity
    linarith only [hg, hA0, this, hX0]
  have haLo : 7 / 200 * (sigJ d ^ 2 * sAngG d) / NTopG d ≤ aLoG d := by
    unfold aLoG
    have hc2 : NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤ NTopG d * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hKεs]) hN.le
    have hc0 : 0 < NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) := by positivity
    have hn0 : 0 ≤ gNumG d - |d.P.A0| := le_trans (by positivity) hnum
    calc 7 / 200 * (sigJ d ^ 2 * sAngG d) / NTopG d = 7 / 100 * (sigJ d ^ 2 * sAngG d) /
      (NTopG d * 2) := by ring
      _ ≤ (gNumG d - |d.P.A0|) / (NTopG d * 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (gNumG d - |d.P.A0|) / (NTopG d * (1 + 2 * (d.L.kGrowthDrift * d.epsS))) :=
          div_le_div_of_nonneg_left hn0 hc0 hc2
  have hbLo : NTopG d * (49 / 200 * sAngG d) ≤ bLoG d := by
    unfold bLoG
    have : (1 / 2) * (49 / 100 * sAngG d) ≤ (1 - d.L.kGrowthDrift * d.epsS) * Real.sin y :=
      mul_le_mul (by linarith only [hKεs]) hsin (by nlinarith only [hsA0]) (by linarith only [hKεs])
    nlinarith only [this, hN]
  have hprod : (9 / 100 * (sigJ d * sAngG d)) ^ 2 ≤ aLoG d * bLoG d := by
    have h0a : 0 ≤ 7 / 200 * (sigJ d ^ 2 * sAngG d) / NTopG d := by positivity
    have h0b : 0 ≤ NTopG d * (49 / 200 * sAngG d) := by positivity
    have := mul_le_mul haLo hbLo h0b (h0a.trans haLo)
    have e : 7 / 200 * (sigJ d ^ 2 * sAngG d) / NTopG d * (NTopG d * (49 / 200 * sAngG d)) =
        343 / 40000 * (sigJ d * sAngG d) ^ 2 := by field_simp; ring
    rw [e] at this
    nlinarith only [this, sq_nonneg (sigJ d * sAngG d)]
  calc 9 / 100 * (sigJ d * sAngG d) = Real.sqrt ((9 / 100 * (sigJ d * sAngG d)) ^ 2) := by cas
    _ ≤ Real.sqrt (aLoG d * bLoG d) := Real.sqrt_le_sqrt hprod

/-- `GcapG` split into the base term, the term of the layer under the newest, and the older
terms. -/
private theorem GcapG_eq_split (d : LeafData) (hj : 1 ≤ d.j) :
    GcapG d (alphaCapG d) = |d.P.A0| * ScapG d +
      AcapG d ⟨d.j - 1, by omega⟩ * (0 * ThTopG d ⟨d.j - 1, by omega⟩ +
        alphaCapG d ⟨d.j - 1, by omega⟩ * ThTopG d ⟨d.j - 1, by omega⟩ + DcapG d ⟨d.j - 1,
          by omega⟩) +
      oldTermsG d := by
  unfold GcapG oldTermsG
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d.j - 1, by omega⟩ : Fin (d.j + 1))),
    ite_eq_left (Fin.lt_def.2 (by simp; omega))]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d.j - 1, by omega⟩ : Fin (d.j + 1))),
    ite_eq_right (by simp), zero_add]
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have hne : k ≠ ⟨d.j - 1, by omega⟩ := (Finset.mem_erase.1 hk).1
  have hkv : k.val ≠ d.j - 1 := fun h ↦ hne (Fin.ext h)
  by_cases h1 : k.val < d.j - 1
  · rw [ite_eq_left (Fin.lt_def.2 (by simp; omega)), ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ ?_)]
    have := Fin.lt_def.1 h; simp at this; omega

/-- In standing, `kLogCoef ≥ 16384 CW Cvth^2`. -/
private theorem kLogCoef_ge (d : LeafData) (hst : GenStanding d) :
    16384 * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kLogCoef := hst.hDom.kLogCoef_dom

/-- The top acoef rate is at most `100 / 7 * (epsS * S + 110 * CW * Cvth * frakSG + O)` plus
`10 * CW * Cvth ^ 2 * frakSG`, once `ScapG ≤ S` and the old terms are at most
`sigJ ^ 2 * sAngG * O`. -/
private theorem raG_le_of_bounds (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {S O : ℝ} (hS : ScapG d ≤ S) (hO0 : 0 ≤ O) (hO : oldTermsG d ≤ (sigJ d ^ 2 * sAngG d) * O) :
    raG d (alphaCapG d) ≤ 100 / 7 * (d.epsS * S + 110 * d.W.CW * d.W.Cvth * frakSG d + O) +
      10 * d.W.CW * d.W.Cvth ^ 2 * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _, _, _, _, _, _, _, _, _, _, _, _, hS14, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS14
  obtain ⟨hsA0, -, -⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr := frakSG_pos d hst
  have hσJ : 0 < sigJ d := by
    unfold sigJ; exact lt_of_lt_of_le zero_lt_one (hS1.2.1 d.j le_rfl)
  have hA0 : |d.P.A0| ≤ d.epsS * (sigJ d ^ 2 * sAngG d) := by
    have h := hS14.2.2.2.1 (d.j + 1) (by omega) le_rfl
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
    unfold sigJ sAngG
    simpa using h
  have hScap0 : 0 ≤ ScapG d := by
    unfold ScapG
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    split_ifs with hk
    · unfold OmCapG ThTopG
      split_ifs with hk2
      · rw [hv.OmOldHiA]; have := sigFrozen_nonneg d hst k (by omega); positivity
      · simp
    · exact le_rfl
  have hB0 : 0 ≤ d.epsS * S + 110 * d.W.CW * d.W.Cvth * frakSG d + O := by
    have h1 := mul_nonneg hεs.le (hScap0.trans hS)
    have h2 : 0 < 110 * d.W.CW * d.W.Cvth * frakSG d := by positivity
    linarith only [h1, h2, hO0]
  have hG : GcapG d (alphaCapG d) ≤ (sigJ d ^ 2 * sAngG d) *
      (d.epsS * S + 110 * d.W.CW * d.W.Cvth * frakSG d + O) := by
    rw [GcapG_eq_split d hj]
    have a1 := mul_le_mul_of_nonneg_right hA0 hScap0
    have a2 := mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ d.epsS * (sigJ d ^ 2 * sAngG d))
    linarith only [a1, a2, parentTerm_le d hst hv, hO]
  have hfloor := gFloor_ge d hst
  have hDpos : 0 < gNumG d - |d.P.A0| := lt_of_lt_of_le (by positivity) hfloor
  have hdiv : GcapG d (alphaCapG d) / (gNumG d - |d.P.A0|) ≤
      100 / 7 * (d.epsS * S + 110 * d.W.CW * d.W.Cvth * frakSG d + O) := by
    rw [div_le_iff₀ hDpos]
    have := mul_le_mul_of_nonneg_left hfloor (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 7) hB0)
    linarith only [hG, this]
  unfold raG
  have hCvv : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have a7 := mul_le_mul_of_nonneg_right hCvv (by positivity : 0 ≤ d.W.CW * frakSG d)
  linarith only [hdiv, rhoCapG_le d hst hv, a7]

/-- In standing with the value facts,
`raG ≤ 2100 CW Cvth^2 frakSG + 320 CW Cvth^2 εs GamTopG / LTopG`. -/
private theorem raG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    raG d (alphaCapG d) ≤ 2100 * d.W.CW * d.W.Cvth ^ 2 * frakSG d +
      320 * d.W.CW * d.W.Cvth ^ 2 * (d.epsS * GamTopG d / LTopG d) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨_, _, _, _, _, _, _, _, _, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS10
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr := frakSG_pos d hst
  have hL1 := one_le_LTopG d hst
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by
    have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by omega) le_rfl).1
    positivity
  have hra := raG_le_of_bounds d hst hv (ScapG_le d hst hv) (by positivity) (oldTermsG_le d hst hv)
  set E := d.epsS * GamTopG d / LTopG d
  have hsε : d.epsS * (d.epsS * sAngG d) ≤ 1 / 64 := by
    have e1 : d.epsS * sAngG d ≤ 1 / 16 := by nlinarith only [hsA1, hεs4, hsA0, hεs]
    have e2 := mul_le_mul hεs4 e1 (by positivity) (by norm_num)
    linarith only [e2]
  have hCv2 : 1 ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have hCvv : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have h0c : 0 ≤ d.W.CW * frakSG d := by positivity
  have h0e : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * E := by positivity
  have a3 := mul_le_mul_of_nonneg_right hsε h0c
  have a4 := mul_le_mul_of_nonneg_right hεs4 h0e
  have a5 := mul_le_mul_of_nonneg_right hCv2 h0c
  have a6 := mul_le_mul_of_nonneg_right hCvv h0c
  linarith only [hra, a3, a4, a5, a6, h0c, h0e]

/-- Below stage `2` there are no older layers and `rbG = 0`. -/
theorem rbG_eq_zero_of_j_lt_two (d : LeafData) (hj1 : d.j < 2) : rbG d = 0 := by
  unfold rbG fbCapG
  rw [Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)]), zero_div]

/-- Below stage `2`, `raG = 0`. -/
theorem raG_eq_zero_of_j_lt_two (d : LeafData) (hj1 : d.j < 2) : raG d (alphaCapG d) = 0 := by
  have hpv : (prevIdx d.j).val = d.j - 1 := rfl
  have hO : ∀ k : Fin (d.j + 1), OmCapG d k = 0 := fun k ↦ by
    unfold OmCapG; rw [ite_eq_right (by omega)]
  have hrc : rhoCapG d = 0 := by unfold rhoCapG; cas
  have hSc : ScapG d = 0 := by
    unfold ScapG
    exact Finset.sum_eq_zero (fun k _ ↦ by rw [hO k]; split_ifs <;> simp)
  have heC : eCapG d = 0 := by
    unfold eCapG; exact Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
  have hD : ∀ k : Fin (d.j + 1), DcapG d k = 0 := fun k ↦ by
    unfold DcapG; rw [ite_eq_right (by omega), heC]
  have hα : ∀ k : Fin (d.j + 1), k < Fin.last d.j → alphaCapG d k = 0 := by
    intro k hk
    have hk0 : k.val = 0 := by have := Fin.lt_def.1 hk; rw [Fin.val_last] at this; omega
    unfold alphaCapG rhoRateAt
    rw [ite_eq_right (fun h ↦ by have := Fin.lt_def.1 h; omega), add_zero]
    exact Finset.sum_eq_zero (fun l _ ↦ by grind)
  have hG : GcapG d (alphaCapG d) = 0 := by
    unfold GcapG; rw [hSc, mul_zero, zero_add]
    exact Finset.sum_eq_zero (fun k _ ↦ by grind)
  unfold raG; rw [hG, hrc, zero_div, add_zero]

/-- With `kLogCoef ≥ 16384 CW Cvth^2`, `(raG + rbG)/2 ≤ (kLogCoef εs / LTopG) sqrt (aLoG bLoG)`. -/
theorem raG_rbG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    (hKlog : 16384 * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kLogCoef) :
    (raG d (alphaCapG d) + rbG d) / 2 ≤
      (d.L.kLogCoef * d.epsS / LTopG d) * Real.sqrt (aLoG d * bLoG d) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hL1 := one_le_LTopG d hst
  have hL0 : 0 < LTopG d := lt_of_lt_of_le zero_lt_one hL1
  have hk0 : 0 ≤ d.L.kLogCoef := le_trans (by positivity) hKlog
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · rw [raG_eq_zero_of_j_lt_two d hj1, rbG_eq_zero_of_j_lt_two d hj1, add_zero, zero_div]
    positivity
  obtain ⟨hS1, _, _, _, _, _, _, _, hS9, _, _, _, _, hS14, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS9 hS14
  obtain ⟨hsA0, _, _⟩ := sAngG_window d hst
  have hσJ : 0 < sigJ d := by
    unfold sigJ; exact lt_of_lt_of_le zero_lt_one (hS1.2.1 d.j le_rfl)
  have hra := raG_le d hst hv
  have hrb := rbG_le d hst hv
  have hsq := sqrt_aLoG_bLoG_ge d hst
  set E := d.epsS * GamTopG d / LTopG d with hE
  have hfrE : frakSG d ≤ E := by
    have h := (hS14.1 (d.j + 1) (by omega) le_rfl).2.2.1
    have e1 : d.j + 1 - 1 = d.j := by omega
    have e2 : d.j + 1 - 2 = d.j - 1 := by omega
    rw [e1, e2] at h
    have h' : LTopG d * frakSG d ≤ d.epsS * GamTopG d := h
    rw [hE, le_div_iff₀ hL0]; linarith only [h']
  have hΓ : GamTopG d ≤ sAngG d * sigJ d := by
    have h := (hS9.1 (d.j + 1) (by omega) le_rfl).2.2.2.1
    have e1 : d.j + 1 - 1 = d.j := by omega
    rw [e1] at h; exact h
  have hEY : E ≤ d.epsS * (sAngG d * sigJ d) / LTopG d := by
    rw [hE, div_le_div_iff_of_pos_right hL0]; exact mul_le_mul_of_nonneg_left hΓ hεs.le
  set Y := d.epsS * (sAngG d * sigJ d) / LTopG d with hY
  have hY0 : 0 ≤ Y := by positivity
  have hCC : 0 ≤ d.W.CW * d.W.Cvth ^ 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left hfrE hCC
  have b2 := mul_le_mul_of_nonneg_left hEY hCC
  have b3 := mul_le_mul_of_nonneg_left hsq (muG_nonneg d hst)
  have e3 : d.L.kLogCoef * d.epsS / LTopG d * (9 / 100 * (sigJ d * sAngG d)) =
      9 / 100 * (d.L.kLogCoef * Y) := by rw [hY]; ring
  have b4 := mul_le_mul_of_nonneg_right hKlog hY0
  have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * Y := by positivity
  linarith only [hra, hrb, b1, b2, b3, e3, b4, h0]

/-- The same bound in standing. -/
theorem raG_rbG_le_of_standing (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    (raG d (alphaCapG d) + rbG d) / 2 ≤
      (d.L.kLogCoef * d.epsS / LTopG d) * Real.sqrt (aLoG d * bLoG d) :=
  raG_rbG_le d hst hv (kLogCoef_ge d hst)

/-- In standing with the value facts, `raG + rbG ≤ 2 kLogCoef εs GamTopG / LTopG`. -/
theorem raG_add_rbG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    raG d (alphaCapG d) + rbG d ≤
      2 * d.L.kLogCoef * d.epsS * GamTopG d / LTopG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hL1 := one_le_LTopG d hst
  have hL0 : 0 < LTopG d := lt_of_lt_of_le zero_lt_one hL1
  have hKlog := kLogCoef_ge d hst
  have hk0 : 0 ≤ d.L.kLogCoef := le_trans (by positivity) hKlog
  obtain ⟨_, _, _, _, _, _, _, _, _, hS10, _, _, _, hS14, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS10 hS14
  have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by omega) le_rfl).1
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by positivity
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · rw [raG_eq_zero_of_j_lt_two d hj1, rbG_eq_zero_of_j_lt_two d hj1, add_zero]
    positivity
  have hra := raG_le d hst hv
  have hrb := rbG_le d hst hv
  set E := d.epsS * GamTopG d / LTopG d with hE
  have hfrE : frakSG d ≤ E := by
    have h := (hS14.1 (d.j + 1) (by omega) le_rfl).2.2.1
    have e1 : d.j + 1 - 1 = d.j := by omega
    have e2 : d.j + 1 - 2 = d.j - 1 := by omega
    rw [e1, e2] at h
    have h' : LTopG d * frakSG d ≤ d.epsS * GamTopG d := h
    rw [hE, le_div_iff₀ hL0]; linarith only [h']
  have hCC : 0 ≤ d.W.CW * d.W.Cvth ^ 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left hfrE hCC
  have b4 := mul_le_mul_of_nonneg_right hKlog hE0
  have e3 : 2 * d.L.kLogCoef * d.epsS * GamTopG d / LTopG d = 2 * (d.L.kLogCoef * E) := by ring
  rw [e3]
  have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * E := by positivity
  linarith only [hra, hrb, b1, b4, h0]

/-- In standing, `raG ≤ kLogCoef (frakSG + εs GamTopG / LTopG)`. -/
theorem raG_le_kLogCoef (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    raG d (alphaCapG d) ≤ d.L.kLogCoef * (frakSG d + d.epsS * GamTopG d / LTopG d) := by
  have hW := hst.hW
  have hεs := hst.hεs
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hL1 := one_le_LTopG d hst
  have hKlog := kLogCoef_ge d hst
  obtain ⟨_, _, _, _, _, _, _, _, _, hS10, _, _, _, _, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS10
  have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by have := hst.one_le; omega) le_rfl).1
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by positivity
  have hfr := frakSG_pos d hst
  have hra := raG_le d hst hv
  set E := d.epsS * GamTopG d / LTopG d
  have b1 := mul_le_mul_of_nonneg_right hKlog hfr.le
  have b2 := mul_le_mul_of_nonneg_right hKlog hE0
  have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d := by positivity
  have h1 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * E := by positivity
  linarith only [hra, b1, b2, h0, h1]

/-- In standing, `rbG ≤ kLogCoef frakSG`. -/
theorem rbG_le_kLogCoef (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    rbG d ≤ d.L.kLogCoef * frakSG d := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hKlog := kLogCoef_ge d hst
  have hfr := frakSG_pos d hst
  have hrb := rbG_le d hst hv
  have b1 := mul_le_mul_of_nonneg_right hKlog hfr.le
  have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d := by positivity
  linarith only [hrb, b1, h0]

/-- In standing, `raG ≤ 2100 CW Cvth^2 frakSG`. -/
private theorem raG_le_frak (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    raG d (alphaCapG d) ≤ 2100 * d.W.CW * d.W.Cvth ^ 2 * frakSG d := by
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨-, -, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr := frakSG_pos d hst
  have hε16 : d.epsS * d.epsS ≤ 1 / 16 := by nlinarith only [hεs4, hεs]
  have hCvv : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have h0c : 0 ≤ d.W.CW * frakSG d := by positivity
  have h0d : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d := by positivity
  have a3 := mul_le_mul_of_nonneg_right hε16 h0d
  have a6 := mul_le_mul_of_nonneg_right hCvv h0c
  linarith only [raG_le_of_bounds d hst hv (ScapG_le_frak d hst hv) (by positivity)
    (oldTermsG_le_frak d hst hv), a3, a6, h0d]

/-- In standing, `raG ≤ kLogCoef frakSG`. -/
theorem raG_le_kLogCoef_frak (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    raG d (alphaCapG d) ≤ d.L.kLogCoef * frakSG d := by
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hKlog := kLogCoef_ge d hst
  have hfr := frakSG_pos d hst
  have hra := raG_le_frak d hst hv
  have b1 := mul_le_mul_of_nonneg_right hKlog hfr.le
  have h0 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d := by positivity
  linarith only [hra, b1, h0]

/-- In standing, along a growth run in the assumed growth boxes whose previous amplitude stays in
its recovered band, the recovered bands `GrowthRecAt` hold and so do the step G windows. -/
theorem growthWindows_of_assumed (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    (hrun : GenGrowthRun d c x)
    (hchi : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (specChi d.cG d.pd d.j).lo' ≤ (specChi d.cG d.pd d.j).f (x t) ∧
        (specChi d.cG d.pd d.j).f (x t) ≤ (specChi d.cG d.pd d.j).hi')
    (hAprev : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (specAPrev d.cG d.pd d.j).lo' ≤ (specAPrev d.cG d.pd d.j).f (x t) ∧
        (specAPrev d.cG d.pd d.j).f (x t) ≤ (specAPrev d.cG d.pd d.j).hi') :
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t)) ∧ GrowthWindows d c x := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hC := hst.hCdef
  -- The drift letter dominates `88 CW Cvth² CS`, which is at least `64 CS CW Cvth²`.
  have hKgd : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift := by
    have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
    have hCv : 0 < d.W.Cvth := zero_lt_one.trans hst.hW.Cvth_gt
    have hCS : 0 < d.W.CS := zero_lt_one.trans hst.hW.CS_gt
    have h := hst.hDom.kGrowthDrift_dom
    have hm : 0 ≤ d.W.CS * d.W.CW * d.W.Cvth ^ 2 := by positivity
    nlinarith
  have hcb : ChartBudget d := chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hC
  have hsg : VthTopSigns d := vthTopSigns_ofLetters d hst hv.vthTopLoA hv.vthTopHiR
    (by rw [hv.vthTopLoR]) hv.OmOldLoA hv.phiTopR1 hv.phiTopR2 hv.vthTopHiA hv.vthOldHiA hC
  have hbud : VthTopBudget d :=
    ⟨hsg, drift_ofLetters d hst hv.vthTopHiA hv.vthOldHiA hv.OmOldHiA hv.vthTopLoR hC hKgd⟩
  obtain ⟨hz1, hΩ0, _, _⟩ := planting_of d hst
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs ⟨d.j - 1, by omega⟩).1)
  have hP2 : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := fun s hs ↦
    (lt_of_le_of_lt hth.z2 ((hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2
      (by simp; omega))).ne'
  have h1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x (Readout.stageSetup d.pd d.j).tin)
      ⟨d.j - 1, by omega⟩ 0 = 0 := by rw [hx0]; exact hz1
  have hΩ : (x (Readout.stageSetup d.pd d.j).tin).Omega ⟨d.j - 1, by omega⟩ = 0
    := by rw [hx0]; exact hΩ0
  have hF : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t) := by
    intro t ht
    refine ⟨hchi t ht, vthTop_window_of d hst hcb hbud hc hrun t ht, ?_, ?_, hAprev t ht,
      fun i hi ↦ assumed_of_mem d hj (hass t ht)
        (BootBReadback.specAOld_mem d.cG d.pd d.j (i := i) hi)⟩
    · have hz := GrowthExact.tiltChart_prev_eq_zero hx hj hdet hP2 h1 t ht
      change -(d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi) ≤
          tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ∧
        tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ≤
          d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi
      have hz' : tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) = 0 := hz
      rw [hz', hv.phiPrevR, zero_mul, neg_zero]; exact ⟨le_rfl, le_rfl⟩
    · have hz := GrowthExact.Omega_prev_eq_zero hx hj hdet hP2 h1 hΩ t ht
      change -(d.cG.box.OmPrevLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j)) ≤
          (x t).Omega (prevIdx d.j) ∧
        (x t).Omega (prevIdx d.j) ≤ d.cG.box.OmPrevHiR * (Frozen.ofStage d.cG.cap d.pd d.j).sig
          (prevIdx d.j)
      have hz' : (x t).Omega (prevIdx d.j) = 0 := hz
      rw [hz', hv.OmPrevLoR, hv.OmPrevHiR, zero_mul, neg_zero]; exact ⟨le_rfl, le_rfl⟩
  exact ⟨hF, growthWindows_of_facts d hst hv hrun hF⟩

end RecoverGTop
end StageAux
end Skeleton
end AffineCore
