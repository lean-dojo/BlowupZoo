/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows
public import AffineCore.Skeleton.Framework.StageAux.RecoverGOldRates

/-!
# The old terms of the growth equation

We define the old terms `oldTermsG` of the rate of the effective gradient on the newest layer, the
contributions of the layers below the one under the newest, and bound them by a multiple of
`sigJ ^ 2 * sAngG` (`oldTermsG_le`, `oldTermsG_le_frak`). `parentTerm_le` bounds the contribution of
the layer under the newest, and `ScapG_le_frak` bounds the strain cap by `26 CW Cvth^2 εs frakSG`.
The windows of the top layer, the caps of the growth boxes and the growth floor `gFloor_ge` are in
`AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows`.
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

/-- In standing, the older amplitude rate bounds are nonnegative. -/
private theorem alphaCapG_nonneg (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) (k : Fin
    (d.j + 1))
    (hk : k.val + 1 ≤ d.j) : 0 ≤ alphaCapG d k := by
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hCW : 0 < d.W.CW := by linarith only [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv.vthOldHiA]; linarith only [hCv]
  have htsb : ∀ a b : Fin (d.j + 1), b.val + 1 ≤ d.j → 0 ≤ tiltSumBetween d.cG d.pd d.j a b := by
    intro a b _
    unfold tiltSumBetween
    refine Finset.sum_nonneg (fun q _ ↦ ?_)
    split_ifs with hq
    · exact mul_nonneg hv0 (hst.growthFacts.tiltS_pos q.val (by omega)).le
    · exact le_rfl
  have hρ : 0 ≤ rhoRateAt d.cG d.pd d.j k := by
    unfold rhoRateAt
    refine Finset.sum_nonneg (fun l _ ↦ ?_)
    split_ifs with hl
    · rw [omOldAbs_eq d hst hv]
      have hσl : 0 ≤ Readout.sigma d.pd l.val := by
        have h := hst.hH.sigma_pos (l.val + 1) (by omega)
        dsimp only [LeafData.S] at h
        rw [Bridge.readout_sigma_succ] at h
        exact h.le
      exact mul_nonneg (by positivity) (htsb l k hk)
    · exact le_rfl
  unfold alphaCapG
  split_ifs with hkp
  · have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    have ha1 : d.cG.box.aOldA < 1 := by
      rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
    have ha0 : 0 ≤ d.cG.box.aOldA := by
      rw [hv.aOldA]; have := hst.hL.kAmpHold_pos; have := hst.hεs; positivity
    have hθ : 0 ≤ thetaOldRateFine d.cG d.pd d.j k := by
      unfold thetaOldRateFine
      apply div_nonneg
      · apply mul_nonneg
        · apply add_nonneg
          · apply mul_nonneg (abs_nonneg _)
            apply add_nonneg (mul_nonneg hv0 (hst.growthFacts.tiltS_pos 0 (by omega)).le)
            exact htsb _ k hk
          · refine Finset.sum_nonneg (fun l _ ↦ ?_)
            split_ifs with hl
            · exact mul_nonneg (by positivity) (htsb l k hk)
            · exact le_rfl
        · rw [omOldAbs_eq d hst hv]
          have h := hst.hH.sigma_pos (k.val + 1) (by omega)
          dsimp only [LeafData.S] at h
          rw [Bridge.readout_sigma_succ] at h
          exact mul_nonneg (by positivity) h.le
      · have h := hst.hH.sigma_pos (k.val + 1) (by omega)
        dsimp only [LeafData.S] at h
        rw [Bridge.readout_sigma_succ] at h
        have : 0 < 1 - d.cG.box.aOldA := by linarith only [ha1]
        positivity
    linarith only [hρ, hθ]
  · linarith only [hρ]

/-- The old terms of the rate of the effective gradient on the newest layer: the contributions of
the layers below the one under the newest. -/
@[expose] def oldTermsG (d : LeafData) : ℝ :=
  ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
    AcapG d k * (0 * ThTopG d k + alphaCapG d k * ThTopG d k + DcapG d k) else 0

/-- In standing, the contribution of the layer under the newest to the gradient rate is bounded by
an explicit multiple of `sigJ^2 sAngG`. -/
theorem parentTerm_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    AcapG d ⟨d.j - 1, by have := hst.one_le; omega⟩ *
        (0 * ThTopG d ⟨d.j - 1, by have := hst.one_le; omega⟩ +
          alphaCapG d ⟨d.j - 1, by have := hst.one_le; omega⟩ *
            ThTopG d ⟨d.j - 1, by have := hst.one_le; omega⟩ +
          DcapG d ⟨d.j - 1, by have := hst.one_le; omega⟩) ≤
      110 * d.W.CW * d.W.Cvth * (sigJ d ^ 2 * sAngG d) * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  obtain ⟨hsA0, _, _⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr0 := (frakSG_pos d hst).le
  have hTh : ThTopG d ⟨d.j - 1, by omega⟩ = sAngG d := by unfold ThTopG; rw [ite_eq_right (by simp)]
  have hD : DcapG d ⟨d.j - 1, by omega⟩ = eCapG d := by unfold DcapG; rw [ite_eq_right (by simp)]
  have hsgJ : (Frozen.ofStage d.cG.cap d.pd d.j).sig ⟨d.j - 1, by omega⟩ = sigJ d := sigJ_eq d hj
  have hA : AcapG d ⟨d.j - 1, by omega⟩ ≤ 2 * sigJ d ^ 2 := by
    unfold AcapG
    rw [hsgJ]
    have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hst.hsmall.ampHold_eps
    have h2 := aPrevTolG_le_half d hst
    have hTol1 : (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d) ≤ 1 := by linarith only [h1, h2, hε4]
    nlinarith only [hTol1, sq_nonneg (sigJ d)]
  have hα : alphaCapG d ⟨d.j - 1, by omega⟩ ≤ 25 / 3 * d.W.CW * d.W.Cvth * frakSG d := by
    unfold alphaCapG
    rw [ite_eq_right (by simp [prevIdx]), add_zero]
    refine le_trans (rhoRateAt_le_unif d.cG d.pd d.j (by rw [hv.vthOldHiA]; linarith only [hCv])
      (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
      (fun l hl ↦ sigFrozen_nonneg d hst l hl) ⟨d.j - 1, by omega⟩ (le_of_eq (Fin.ext rfl))) ?_
    exact rhoEnv_le d hst hv
  have hα0 := alphaCapG_nonneg d hst hv ⟨d.j - 1, by omega⟩ (by simp; omega)
  have he := eCapG_le d hst hv
  have he0 := eCapG_nonneg d hst hv
  rw [hTh, hD, zero_mul, zero_add]
  have hin : alphaCapG d ⟨d.j - 1, by omega⟩ * sAngG d + eCapG d ≤
      (25 / 3 * d.W.CW * d.W.Cvth * frakSG d) * sAngG d
        + 18 * d.W.CW * d.W.Cvth * sAngG d * frakSG d :=
    add_le_add (mul_le_mul_of_nonneg_right hα hsA0.le) he
  have hin0 : 0 ≤ alphaCapG d ⟨d.j - 1, by omega⟩ * sAngG d + eCapG d := by positivity
  calc AcapG d ⟨d.j - 1, by omega⟩ * (alphaCapG d ⟨d.j - 1, by omega⟩ * sAngG d + eCapG d)
      ≤ (2 * sigJ d ^ 2) * ((25 / 3 * d.W.CW * d.W.Cvth * frakSG d) * sAngG d +
          18 * d.W.CW * d.W.Cvth * sAngG d * frakSG d) := mul_le_mul hA hin hin0 (by positivity)
    _ = 158 / 3 * d.W.CW * d.W.Cvth * (sigJ d ^ 2 * sAngG d) * frakSG d := by ring
    _ ≤ 110 * d.W.CW * d.W.Cvth * (sigJ d ^ 2 * sAngG d) * frakSG d := by nlinarith

/-- In standing, for an old layer `k` the term `σ_{k+1}^2 thetaOldRateFine k` is at most
`4 CW σ_{k+1} (3 Cvth εs^2 σ_{j-1}^2 + 7 Cvth σ_{j-2} frakSG)`. -/
private theorem oldTermsG_le_core_theta (d : LeafData) (hst : GenStanding d)
    (hv : GrowthValues d) (hj2 : 2 ≤ d.j) (k : Fin (d.j + 1)) (hk : k.val < d.j - 1) :
    (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) ^ 2 * thetaOldRateFine d.cG d.pd d.j k ≤
      4 * d.W.CW * (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) *
        (3 * d.W.Cvth * (d.epsS ^ 2 * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) ^ 2) +
          7 * d.W.Cvth * ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) * frakSG d)) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, _, _, _, hS7, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3 hS7 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ
  have hsigEq' : ∀ kk : Fin (d.j + 1), Readout.sigma d.pd kk.val = σ (kk.val + 1) := by
    intro kk; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr := frakSG_pos d hst
  have hσj1 := hσpos (d.j - 1) (by omega)
  have hσj2 := hσpos (d.j - 2) (by omega)
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv.vthOldHiA]; linarith only [hCv]
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : d.cG.box.aOldA < 1 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have ha0 : 0 ≤ d.cG.box.aOldA := by
    rw [hv.aOldA]; have := hst.hL.kAmpHold_pos; positivity
  have ha12 : d.cG.box.aOldA ≤ 1 / 2 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have hA0 : |(Readout.stageSetup d.pd d.j).P.A0| ≤ d.epsS ^ 2 * σ (d.j - 1) ^ 2 := by
    have hA0eq : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    rw [hA0eq, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
    have h := hS7.2.1 (by omega)
    have hm := sigmaClock_mono d hst (p := 1) (q := d.j - 1) (by omega) (by omega)
    have h1 : 0 ≤ σ 1 := (hσpos 1 (by omega)).le
    nlinarith only [h, hm, h1, pow_le_pow_left₀ h1 hm 2, sq_nonneg d.epsS]
  have hkp : k < prevIdx d.j := Fin.lt_def.2 hk
  have hσk := hσpos (k.val + 1) (by omega)
  have hθk := sigmaSq_mul_thetaOldRateFine_le d.cG d.pd d.j hv0
    (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
    (fun l hl ↦ by rw [hsigEq']; exact hσpos (l.val + 1) (by omega)) ha0 ha1 k hkp
  rw [omOldAbs_eq d hst hv, hsigEq'] at hθk
  have hbrA : |(Readout.stageSetup d.pd d.j).P.A0| *
      (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + oldTiltSum d.cG d.pd d.j ⟨0, by omega⟩) ≤
      3 * d.W.Cvth * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) := by
    have hs1 : Readout.tiltS d.pd 0 < 1 := by
      have e0 : Readout.tiltS d.pd 0 = s (0 + 1) := tiltS_eq_tiltAlong d.W d.P d.N1 d.k 0
      rw [e0]
      change stageTilt d.P 1 _ _ _ < 1
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_lt_one
    have hs10 : 0 < Readout.tiltS d.pd 0 := hst.growthFacts.tiltS_pos 0 (by omega)
    obtain ⟨h00, h0⟩ := oldTiltSum_le_lin d hst hv ⟨0, by omega⟩ (by simp; omega)
    have hs2 : s (0 + 2) ≤ d.epsS := (hS3.1 2 (le_refl 2) (by omega)).2.1
    have hbr : d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + oldTiltSum d.cG d.pd d.j ⟨0,
      by omega⟩ ≤
        3 * d.W.Cvth := by
      have e1 : d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 ≤ 2 * d.W.Cvth := by
        rw [hv.vthOldHiA]; nlinarith only [hs1, hs10, hCv]
      have e2 : 5 / 2 * d.W.Cvth * s (0 + 2) ≤ d.W.Cvth := by nlinarith only [hs2, hεs4, hCv]
      exact (add_le_add e1 (h0.trans e2)).trans (by linarith only [hCv])
    have hbr0 : 0 ≤ d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + oldTiltSum d.cG d.pd d.j ⟨0,
      by omega⟩ :=
      add_nonneg (mul_nonneg hv0 hs10.le) h00
    calc _ ≤ (d.epsS ^ 2 * σ (d.j - 1) ^ 2) * (3 * d.W.Cvth) :=
          mul_le_mul hA0 hbr hbr0 (by positivity)
      _ = _ := by ring
  have hbrB : (∑ l : Fin (d.j + 1), if l < k then
      (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * oldTiltSum d.cG d.pd d.j l else 0) ≤
      7 * d.W.Cvth * (σ (d.j - 2) * frakSG d) := by
    have h1 : (∑ l : Fin (d.j + 1), if l < k then
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * oldTiltSum d.cG d.pd d.j l else 0) ≤
        ∑ l : Fin (d.j + 1), if l.val < d.j - 1 then
          (15 / 4 * d.W.Cvth * σ (d.j - 2)) * (σ (l.val + 1) * s (l.val + 2)) else 0 := by
      refine Finset.sum_le_sum (fun l _ ↦ ?_)
      by_cases hl : l < k
      · have hlv := Fin.lt_def.1 hl
        rw [ite_eq_left hl, ite_eq_left (by omega), hsigEq']
        obtain ⟨hΘl0, hΘl⟩ := oldTiltSum_le_lin d hst hv l (by omega)
        have hσl := hσpos (l.val + 1) (by omega)
        have hσl' : σ (l.val + 1) ≤ σ (d.j - 2) := sigmaClock_mono d hst (by omega) (by omega)
        have e1 : (1 + d.cG.box.aOldA) * σ (l.val + 1) ^ 2 ≤ 3 / 2 * (σ (d.j - 2) * σ
          (l.val + 1)) := by
          nlinarith only [ha12, hσl', hσl, ha0]
        calc (1 + d.cG.box.aOldA) * σ (l.val + 1) ^ 2 * oldTiltSum d.cG d.pd d.j l
            ≤ (3 / 2 * (σ (d.j - 2) * σ (l.val + 1))) * (5 / 2 * d.W.Cvth * s (l.val + 2)) :=
              mul_le_mul e1 hΘl hΘl0 (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right hl]
        split_ifs with hl2
        · have := hσpos (l.val + 1) (by omega)
          have := (hS3.1 (l.val + 2) (by omega) (by omega)).1
          positivity
        · exact le_rfl
    refine h1.trans ?_
    rw [sum_fin_lt_eq d.j (fun p ↦ (15 / 4 * d.W.Cvth * σ (d.j - 2)) * (σ (p + 1) * s (p + 2))),
      ← Finset.mul_sum]
    have hM := mixed_sum_le hS9 hS10 hj2 (Nat.le_succ d.j) hεs.le
    have hM0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) :=
      Finset.sum_nonneg (fun p hp ↦ by
        have hp' := Finset.mem_range.1 hp
        exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
    have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
    have hsj : 0 < s d.j := (hS3.1 d.j hj2 (by omega)).1
    have hss0 : 0 ≤ s d.j * σ (d.j - 1) := (mul_pos hsj hσj1).le
    have hM2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) ≤ 5 / 3 * (s d.j * σ
      (d.j - 1)) := by
      have h7 := mul_le_mul_of_nonneg_right h34 hM0
      nlinarith only [hM, h7, hεs4, hss0]
    have hfrq : frakSG d = s d.j * σ (d.j - 1) := rfl
    rw [hfrq]
    have c0 : 0 ≤ 15 / 4 * d.W.Cvth * σ (d.j - 2) := by positivity
    have h8 := mul_le_mul_of_nonneg_left hM2 c0
    have h9 : 0 ≤ d.W.Cvth * (σ (d.j - 2) * (s d.j * σ (d.j - 1))) := by positivity
    nlinarith only [h8, h9]
  refine hθk.trans ?_
  have hc : 2 * d.W.CW / (1 - d.cG.box.aOldA) ≤ 4 * d.W.CW := by
    rw [div_le_iff₀ (by linarith only [ha1])]; nlinarith only [ha12, hCW]
  have hsum0 : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| *
      (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + oldTiltSum d.cG d.pd d.j ⟨0, by omega⟩) +
      ∑ l : Fin (d.j + 1), if l < k then
        (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * oldTiltSum d.cG d.pd d.j l
      else 0 := by
    apply add_nonneg
    · apply mul_nonneg (abs_nonneg _)
      obtain ⟨h00, _⟩ := oldTiltSum_le_lin d hst hv ⟨0, by omega⟩ (by simp; omega)
      have := mul_nonneg hv0 (hst.growthFacts.tiltS_pos 0 (by omega)).le
      exact add_nonneg this h00
    · refine Finset.sum_nonneg (fun l _ ↦ ?_)
      split_ifs with hl
      · have hlv := Fin.lt_def.1 hl
        obtain ⟨hΘl0, _⟩ := oldTiltSum_le_lin d hst hv l (by omega)
        positivity
      · exact le_rfl
  calc 2 * d.W.CW / (1 - d.cG.box.aOldA) * σ (k.val + 1) *
        (|(Readout.stageSetup d.pd d.j).P.A0| *
          (d.cG.box.vthOldHiA * Readout.tiltS d.pd 0 + oldTiltSum d.cG d.pd d.j ⟨0, by omega⟩) +
        ∑ l : Fin (d.j + 1), if l < k then
          (1 + d.cG.box.aOldA) * Readout.sigma d.pd l.val ^ 2 * oldTiltSum d.cG d.pd d.j l
        else 0)
      ≤ (4 * d.W.CW * σ (k.val + 1)) * (3 * d.W.Cvth * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) +
          7 * d.W.Cvth * (σ (d.j - 2) * frakSG d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc hσk.le) (add_le_add hbrA hbrB) hsum0
          (by positivity)
    _ = _ := by ring

/-- In standing, the sweep cap `SkCapG d k` of an old layer is at most `27 CW σ_{j-2}`. -/
private theorem oldTermsG_le_core_Sk (d : LeafData) (hst : GenStanding d)
    (hv : GrowthValues d) (hj2 : 2 ≤ d.j) (k : Fin (d.j + 1)) (hk : k.val < d.j - 1) :
    SkCapG d k ≤ 27 * d.W.CW * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) := by
  have hj := hst.one_le
  have hW := hst.hW
  obtain ⟨hS1, _, _, _, _, _, _, _, _, _, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hσj2 := hσpos (d.j - 2) (by omega)
  unfold SkCapG
  have h1 : (∑ l : Fin (d.j + 1), if l < k then 1 * OmCapG d l * Real.pi ^ 2 else 0) ≤
      ∑ l : Fin (d.j + 1), if l.val < k.val + 1 - 1 then (2 * d.W.CW * Real.pi ^ 2) * σ
        (l.val + 1) else 0 := by
    refine Finset.sum_le_sum (fun l _ ↦ ?_)
    by_cases hl : l < k
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
      unfold OmCapG; rw [ite_eq_left (by omega), hv.OmOldHiA, hsigEq]
      nlinarith only [hσpos (l.val + 1) (by omega), hCW, Real.pi_pos]
    · rw [ite_eq_right hl, ite_eq_right (by have := Fin.lt_def.not.1 hl; omega)]
  refine h1.trans ?_
  have h2 : (∑ l : Fin (d.j + 1), if l.val < k.val + 1 - 1 then (2 * d.W.CW * Real.pi ^ 2) * σ
    (l.val + 1)
      else 0) = (2 * d.W.CW * Real.pi ^ 2) * ∑ p ∈ Finset.range (k.val + 1 - 1), σ (p + 1) := by
    rw [Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < k.val + 1 - 1 then
      (2 * d.W.CW * Real.pi ^ 2) * σ (n + 1)
      else 0) (d.j + 1), ← Finset.sum_filter]
    congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h2]
  have hCs := clock_sum_le hS1 (j := k.val + 1) (by omega) (by omega) (by linarith only [hεs4])
  have hσk2 : σ (k.val + 1 - 1) ≤ σ (d.j - 2) := sigmaClock_mono d hst (by omega) (by omega)
  have hCs0 : 0 ≤ ∑ p ∈ Finset.range (k.val + 1 - 1), σ (p + 1) :=
    Finset.sum_nonneg (fun p hp ↦ by grind)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have h7 := mul_le_mul_of_nonneg_right h34 hCs0
  have hπ : Real.pi ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hS : (∑ p ∈ Finset.range (k.val + 1 - 1), σ (p + 1)) ≤ 4 / 3 * σ (d.j - 2) := by linarith
  have c1 : 0 ≤ 2 * d.W.CW * Real.pi ^ 2 := by positivity
  have h8 := mul_le_mul_of_nonneg_left hS c1
  have h9 : 0 ≤ d.W.CW * σ (d.j - 2) := (mul_pos hCW hσj2).le
  nlinarith only [h8, hπ, h9]

/-- In standing, each old-layer summand of `oldTermsG` is at most a quadratic plus a linear
term in `σ_{k+1}`. -/
private theorem oldTermsG_le_core_term (d : LeafData) (hst : GenStanding d)
    (hv : GrowthValues d) (hj2 : 2 ≤ d.j) (k : Fin (d.j + 1)) (hk : k.val < d.j - 1) :
    AcapG d k * (0 * ThTopG d k + alphaCapG d k * ThTopG d k + DcapG d k) ≤
      (2 * d.W.Cvth * (25 / 3 * d.W.CW * d.W.Cvth * frakSG d) + 2 * ScapG d) *
          (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) ^ 2 +
        (8 * d.W.CW * d.W.Cvth ^ 2 *
              (3 * (d.epsS ^ 2 * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) ^ 2) +
                7 * ((Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) * frakSG d)) +
            54 * d.W.CW * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 2) *
              (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) *
          (Protocol.readout d.W d.P d.N1 d.k).sigma (k.val + 1) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _, hS3, _, _, _, _, _, _, _, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS3
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  have hsigEq' : ∀ kk : Fin (d.j + 1), Readout.sigma d.pd kk.val = σ (kk.val + 1) := by
    intro kk; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr := frakSG_pos d hst
  have hσj2 := hσpos (d.j - 2) (by omega)
  have hRenv := rhoEnv_le d hst hv
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv.vthOldHiA]; linarith only [hCv]
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : d.cG.box.aOldA < 1 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have ha0 : 0 ≤ d.cG.box.aOldA := by
    rw [hv.aOldA]; have := hst.hL.kAmpHold_pos; positivity
  have ha12 : d.cG.box.aOldA ≤ 1 / 2 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have hTol1 : (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d) ≤ 1 := by
    have h1 := hst.hsmall.ampHold_eps
    have h2 := aPrevTolG_le_half d hst
    linarith only [h1, h2, hε4]
  have hScap0 : 0 ≤ ScapG d := by
    unfold ScapG
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    split_ifs with hk
    · unfold OmCapG ThTopG
      split_ifs with hk2
      · rw [hv.OmOldHiA]; have := sigFrozen_nonneg d hst k (by omega); positivity
      · simp
    · exact le_rfl
  have hkp : k < prevIdx d.j := Fin.lt_def.2 hk
  have hσk := hσpos (k.val + 1) (by omega)
  have hσk' : σ (k.val + 1) ≤ σ (d.j - 1) := sigmaClock_mono d hst (by omega) (by omega)
  have hAc : AcapG d k ≤ 2 * σ (k.val + 1) ^ 2 := by
    unfold AcapG; rw [hsigEq]; nlinarith only [hTol1, sq_nonneg (σ (k.val + 1))]
  obtain ⟨hΘ0, hΘ⟩ := oldTiltSum_le_lin d hst hv k hk
  have hsk2 : s (k.val + 2) ≤ d.epsS := (hS3.1 (k.val + 2) (by omega) (by omega)).2.1
  have hTh : ThTopG d k ≤ d.W.Cvth := by
    unfold ThTopG; rw [ite_eq_left hk]
    nlinarith only [hΘ, hsk2, hεs4, hsA1, hCv]
  have hTh0 : 0 ≤ ThTopG d k := by unfold ThTopG; rw [ite_eq_left hk]; linarith only [hΘ0, hsA0]
  have hρk : rhoRateAt d.cG d.pd d.j k ≤ 25 / 3 * d.W.CW * d.W.Cvth * frakSG d :=
    (rhoRateAt_le_unif d.cG d.pd d.j hv0 (fun l hl ↦ hst.growthFacts.tiltS_pos l.val (by omega))
      (fun l hl ↦ sigFrozen_nonneg d hst l hl) k hkp.le).trans hRenv
  have hθ2 := oldTermsG_le_core_theta d hst hv hj2 k hk
  have hSk := oldTermsG_le_core_Sk d hst hv hj2 k hk
  have hDk : DcapG d k = SkCapG d k + ScapG d := by unfold DcapG; rw [ite_eq_left hk]
  have hαeq : alphaCapG d k = rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k := by
    unfold alphaCapG; rw [ite_eq_left hkp]
  rw [zero_mul, zero_add, hDk, hαeq]
  have hρ0 : 0 ≤ rhoRateAt d.cG d.pd d.j k := by
    have := alphaCapG_nonneg d hst hv k (by omega)
    unfold rhoRateAt
    refine Finset.sum_nonneg (fun l _ ↦ ?_)
    split_ifs with hl
    · rw [omOldAbs_eq d hst hv]
      have hσl : 0 ≤ Readout.sigma d.pd l.val := sigFrozen_nonneg d hst l (by omega)
      apply mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (by positivity) hσl))
      unfold tiltSumBetween
      refine Finset.sum_nonneg (fun q _ ↦ ?_)
      split_ifs with hq
      · exact mul_nonneg hv0 (hst.growthFacts.tiltS_pos q.val (by omega)).le
      · exact le_rfl
    · exact le_rfl
  have hθ0 : 0 ≤ thetaOldRateFine d.cG d.pd d.j k := by
    have := alphaCapG_nonneg d hst hv k (by omega)
    rw [hαeq] at this
    by_contra hneg; push Not at hneg
    unfold thetaOldRateFine at hneg
    apply absurd hneg; push Not
    apply div_nonneg
    · apply mul_nonneg
      · apply add_nonneg
        · apply mul_nonneg (abs_nonneg _)
          obtain ⟨_, _⟩ := oldTiltSum_le_lin d hst hv ⟨0, by omega⟩ (by simp; omega)
          have := mul_nonneg hv0 (hst.growthFacts.tiltS_pos 0 (by omega)).le
          unfold tiltSumBetween
          apply add_nonneg this
          refine Finset.sum_nonneg (fun q _ ↦ ?_)
          split_ifs with hq
          · exact mul_nonneg hv0 (hst.growthFacts.tiltS_pos q.val (by omega)).le
          · exact le_rfl
        · refine Finset.sum_nonneg (fun l _ ↦ ?_)
          split_ifs with hl
          · apply mul_nonneg (by positivity)
            unfold tiltSumBetween
            refine Finset.sum_nonneg (fun q _ ↦ ?_)
            split_ifs with hq
            · exact mul_nonneg hv0 (hst.growthFacts.tiltS_pos q.val (by omega)).le
            · exact le_rfl
          · exact le_rfl
      · rw [omOldAbs_eq d hst hv, hsigEq']; positivity
    · rw [hsigEq']; have : 0 < 1 - d.cG.box.aOldA := by linarith only [ha1]
      positivity
  have hmain : AcapG d k *
    ((rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) * ThTopG d k +
      (SkCapG d k + ScapG d)) ≤
      2 * σ (k.val + 1) ^ 2 * (rhoRateAt d.cG d.pd d.j k * d.W.Cvth + (27 * d.W.CW * σ
        (d.j - 2) + ScapG d)) +
        2 * (σ (k.val + 1) ^ 2 * thetaOldRateFine d.cG d.pd d.j k) * d.W.Cvth := by
    have hSk0 : 0 ≤ SkCapG d k := by
      unfold SkCapG
      refine Finset.sum_nonneg (fun l _ ↦ ?_)
      split_ifs with hl
      · unfold OmCapG; split_ifs
        · rw [hv.OmOldHiA]; have := sigFrozen_nonneg d hst l (by omega); positivity
        · simp
      · exact le_rfl
    have e1 : (rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) * ThTopG d k ≤
        (rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) * d.W.Cvth :=
      mul_le_mul_of_nonneg_left hTh (by linarith only [hρ0, hθ0])
    have e2 : SkCapG d k + ScapG d ≤ 27 * d.W.CW * σ (d.j - 2) + ScapG d := by linarith only [hSk]
    have e3 : 0 ≤ (rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) * ThTopG d k +
        (SkCapG d k + ScapG d) := by
      have := mul_nonneg (by linarith only [hρ0, hθ0] : (0 : ℝ) ≤ rhoRateAt d.cG d.pd d.j k +
        thetaOldRateFine d.cG d.pd d.j k) hTh0
      linarith only [this, hSk0, hScap0]
    have h4 := mul_le_mul hAc (add_le_add e1 e2) e3 (by positivity)
    have e5 : 2 * σ (k.val + 1) ^ 2 *
      ((rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) *
        d.W.Cvth + (27 * d.W.CW * σ (d.j - 2) + ScapG d)) =
        2 * σ (k.val + 1) ^ 2 * (rhoRateAt d.cG d.pd d.j k * d.W.Cvth + (27 * d.W.CW * σ
          (d.j - 2) + ScapG d)) +
        2 * (σ (k.val + 1) ^ 2 * thetaOldRateFine d.cG d.pd d.j k) * d.W.Cvth := by ring
    linarith only [h4, e5]
  refine hmain.trans ?_
  have f1 : 2 * σ (k.val + 1) ^ 2 * (rhoRateAt d.cG d.pd d.j k * d.W.Cvth) ≤
      2 * σ (k.val + 1) ^ 2 * ((25 / 3 * d.W.CW * d.W.Cvth * frakSG d) * d.W.Cvth) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρk (by linarith only [hCv]))
      (by positivity)
  have f2 : 2 * (σ (k.val + 1) ^ 2 * thetaOldRateFine d.cG d.pd d.j k) * d.W.Cvth ≤
      2 * (4 * d.W.CW * σ (k.val + 1) * (3 * d.W.Cvth * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) +
        7 * d.W.Cvth * (σ (d.j - 2) * frakSG d))) * d.W.Cvth :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2 (by norm_num))
      (by linarith only [hCv])
  have g0 : 0 ≤ 54 * d.W.CW * σ (d.j - 2) * σ (k.val + 1) := by positivity
  have g1 := mul_le_mul_of_nonneg_left hσk' g0
  nlinarith only [f1, f2, g1]

/-- In standing, `oldTermsG` is at most `sigJ^2 sAngG (146/5 CW Cvth^2 frakSG)` plus
`32/15 εs sigJ^2 sAngG ScapG`. -/
private theorem oldTermsG_le_core (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    oldTermsG d ≤ (sigJ d ^ 2 * sAngG d) * (146 / 5 * d.W.CW * d.W.Cvth ^ 2 * frakSG d) +
      32 / 15 * (d.epsS * (sigJ d ^ 2 * sAngG d)) * ScapG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, hS4, hS5, _, hS7, _, hS9, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS5 hS7 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  have hsigEq' : ∀ kk : Fin (d.j + 1), Readout.sigma d.pd kk.val = σ (kk.val + 1) := by
    intro kk; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hσ1 : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 1 ≤ σ q := fun q hq ↦ hS1.2.1 q hq
  have hfr := frakSG_pos d hst
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by
    have hL := one_le_LTopG d hst
    have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by omega) le_rfl).1
    positivity
  have hX : sigJ d ^ 2 * sAngG d = LTopG d * sigJ d * σ (d.j - 1) := sigJsq_sAng_eq d hst
  have hL1 := one_le_LTopG d hst
  have hσJ : 0 < sigJ d := by have := hσpos d.j (by omega); exact this
  unfold oldTermsG
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        AcapG d k * (0 * ThTopG d k + alphaCapG d k * ThTopG d k + DcapG d k) else 0) = 0 :=
      Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
    rw [hzero]
    have hSc : ScapG d = 0 := by
      unfold ScapG
      exact Finset.sum_eq_zero (fun k _ ↦ by
        have hO : OmCapG d k = 0 := by unfold OmCapG; rw [ite_eq_right (by omega)]
        rw [hO]; split_ifs <;> simp)
    rw [hSc, mul_zero, add_zero]
    have : 0 ≤ (sigJ d ^ 2 * sAngG d) * (146 / 5 * d.W.CW * d.W.Cvth ^ 2 * frakSG d) := by
      positivity
    linarith only [this]
  have hσj1 := hσpos (d.j - 1) (by omega)
  have hσj2 := hσpos (d.j - 2) (by omega)
  have hεj : σ (d.j - 1) ≤ d.epsS * σ d.j := by
    have := (hS1.1 d.j hj (by omega)).2; simpa using this
  have hεj2 : σ (d.j - 2) ≤ d.epsS * σ (d.j - 1) := by
    have := (hS1.1 (d.j - 1) (by omega) (by omega)).2
    have e : d.j - 1 - 1 = d.j - 2 := by omega
    rw [e] at this; exact this
  have hcube : σ (d.j - 1) ^ 3 ≤ σ d.j := by
    have := (hS1.1 d.j hj (by omega)).1; simpa using this
  have hpp := sigma_pp_le_frakSG d hst hj2
  have hRenv := rhoEnv_le d hst hv
  have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv.vthOldHiA]; linarith only [hCv]
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : d.cG.box.aOldA < 1 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have ha0 : 0 ≤ d.cG.box.aOldA := by
    rw [hv.aOldA]; have := hst.hL.kAmpHold_pos; positivity
  have ha12 : d.cG.box.aOldA ≤ 1 / 2 := by
    rw [hv.aOldA]; have := hst.hsmall.ampHold_eps; linarith only [this, hε4]
  have hTol1 : (2 * (d.L.kAmpHold * d.epsS) + aPrevTolG d) ≤ 1 := by
    have h1 := hst.hsmall.ampHold_eps
    have h2 := aPrevTolG_le_half d hst
    linarith only [h1, h2, hε4]
  have hA0 : |(Readout.stageSetup d.pd d.j).P.A0| ≤ d.epsS ^ 2 * σ (d.j - 1) ^ 2 := by
    have hA0eq : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    rw [hA0eq, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
    have h := hS7.2.1 (by omega)
    have hm := sigmaClock_mono d hst (p := 1) (q := d.j - 1) (by omega) (by omega)
    have h1 : 0 ≤ σ 1 := (hσpos 1 (by omega)).le
    nlinarith only [h, hm, h1, pow_le_pow_left₀ h1 hm 2, sq_nonneg d.epsS]
  have hScap0 : 0 ≤ ScapG d := by
    unfold ScapG
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    split_ifs with hk
    · unfold OmCapG ThTopG
      split_ifs with hk2
      · rw [hv.OmOldHiA]; have := sigFrozen_nonneg d hst k (by omega); positivity
      · simp
    · exact le_rfl
  have hterm := oldTermsG_le_core_term d hst hv hj2
  set E := d.epsS * GamTopG d / LTopG d
  have hsum : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
      AcapG d k * (0 * ThTopG d k + alphaCapG d k * ThTopG d k + DcapG d k) else 0) ≤
      ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        (2 * d.W.Cvth * (25 / 3 * d.W.CW * d.W.Cvth * frakSG d) + 2 * ScapG d) *
            σ (k.val + 1) ^ 2 +
          (8 * d.W.CW * d.W.Cvth ^ 2 * (3 * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) +
              7 * (σ (d.j - 2) * frakSG d)) +
            54 * d.W.CW * σ (d.j - 2) * σ (d.j - 1)) * σ (k.val + 1) else 0 := by
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    split_ifs with hk
    · exact hterm k hk
    · exact le_rfl
  refine hsum.trans ?_
  rw [sum_fin_lt_eq d.j (fun p ↦
      (2 * d.W.Cvth * (25 / 3 * d.W.CW * d.W.Cvth * frakSG d) + 2 * ScapG d) * σ (p + 1) ^ 2 +
        (8 * d.W.CW * d.W.Cvth ^ 2 * (3 * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) +
            7 * (σ (d.j - 2) * frakSG d)) +
          54 * d.W.CW * σ (d.j - 2) * σ (d.j - 1)) * σ (p + 1)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSq : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) ^ 2) ≤ 16 / 15 * σ (d.j - 1) ^ 2 :=
    oldSqSum_le d hst
  have hLin : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1)) ≤ 4 / 3 * σ (d.j - 1) := by
    have hCs := clock_sum_le hS1 hj (Nat.le_succ d.j) (by linarith only [hεs4])
    have hCs0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) :=
      Finset.sum_nonneg (fun p hp ↦ (hσpos (p + 1)
        (by have hp' := Finset.mem_range.1 hp; omega)).le)
    have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
    have h7 := mul_le_mul_of_nonneg_right h34 hCs0
    linarith only [hCs, h7]
  have hA0' : 0 ≤ 2 * d.W.Cvth * (25 / 3 * d.W.CW * d.W.Cvth * frakSG d) + 2 * ScapG d := by
    positivity
  have hB0' : 0 ≤ 8 * d.W.CW * d.W.Cvth ^ 2 * (3 * (d.epsS ^ 2 * σ (d.j - 1) ^ 2) +
      7 * (σ (d.j - 2) * frakSG d)) + 54 * d.W.CW * σ (d.j - 2) * σ (d.j - 1) := by positivity
  have m1 := mul_le_mul_of_nonneg_left hSq hA0'
  have m2 := mul_le_mul_of_nonneg_left hLin hB0'
  have hσj0 : 0 < σ d.j := hσpos d.j (by omega)
  have hX' : sigJ d ^ 2 * sAngG d = LTopG d * σ d.j * σ (d.j - 1) := hX
  have hpp' : σ (d.j - 2) ≤ frakSG d := hpp
  have c1 : σ (d.j - 1) ^ 2 ≤ d.epsS * (sigJ d ^ 2 * sAngG d) := by
    have p1 := mul_le_mul_of_nonneg_right hεj hσj1.le
    have p2 := mul_le_mul_of_nonneg_right hL1
      (by positivity : (0 : ℝ) ≤ d.epsS * σ d.j * σ (d.j - 1))
    rw [hX']; nlinarith only [p1, p2]
  have c2 : σ (d.j - 2) * σ (d.j - 1) ≤ d.epsS ^ 2 * (sigJ d ^ 2 * sAngG d) := by
    have p1 := mul_le_mul_of_nonneg_right hεj2 hσj1.le
    have p2 := mul_le_mul_of_nonneg_left c1 hεs.le
    nlinarith only [p1, p2]
  have c3 : σ (d.j - 1) ^ 3 ≤ (sigJ d ^ 2 * sAngG d) * frakSG d := by
    have hfr1 : 1 ≤ frakSG d := (hσ1 (d.j - 2) (by omega)).trans hpp'
    have p1 : 1 ≤ LTopG d * σ (d.j - 1) * frakSG d :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1
        (hσ1 (d.j - 1) (by omega))) hfr1
    have p2 := mul_le_mul_of_nonneg_left p1 hσj0.le
    rw [hX']; nlinarith only [hcube, p2]
  have c4 : σ (d.j - 2) * σ (d.j - 1) ^ 2 ≤ d.epsS * (sigJ d ^ 2 * sAngG d) * frakSG d := by
    have p1 := mul_le_mul hpp' c1 (sq_nonneg _) hfr.le
    nlinarith only [p1]
  have hε16 : d.epsS ^ 2 ≤ 1 / 16 := by nlinarith only [hεs4, hεs]
  have hCv2 : 1 ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have h0a : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d * (sigJ d ^ 2 * sAngG d) := by positivity
  have h0c : 0 ≤ d.W.CW * frakSG d * (sigJ d ^ 2 * sAngG d) := by positivity
  have q1 := mul_le_mul_of_nonneg_left c1
    (by positivity : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d)
  have q13 := mul_le_mul_of_nonneg_right hεs4 h0a
  have q2 := mul_le_mul_of_nonneg_left c1 hScap0
  have q12 := mul_le_mul_of_nonneg_right hCv2 h0c
  have q6 := mul_le_mul_of_nonneg_left c3
    (by positivity : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * d.epsS ^ 2)
  have q8 := mul_le_mul_of_nonneg_right hε16 h0a
  have q9 := mul_le_mul_of_nonneg_left c2
    (by positivity : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d)
  have q10 := mul_le_mul_of_nonneg_left c4 hCW.le
  have q11 := mul_le_mul_of_nonneg_right hεs4 h0c
  linarith only [m1, m2, q1, q13, q2, q12, q6, q8, q9, q10, q11, h0a, h0c]

/-- In standing,
`oldTermsG ≤ sigJ^2 sAngG (30 CW Cvth^2 frakSG + 15 CW Cvth^2 εs GamTopG / LTopG)`. -/
theorem oldTermsG_le (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    oldTermsG d ≤ (sigJ d ^ 2 * sAngG d) *
      (30 * d.W.CW * d.W.Cvth ^ 2 * frakSG d + 15 * d.W.CW * d.W.Cvth ^ 2 *
        (d.epsS * GamTopG d / LTopG d)) := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _, _, _, _, _, _, _, _, hS10, _⟩ := hst.hschedF (d.j + 1)
    (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1 hS10
  obtain ⟨hsA0, hsA1, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr := frakSG_pos d hst
  have hL1 := one_le_LTopG d hst
  have hE0 : 0 ≤ d.epsS * GamTopG d / LTopG d := by
    have hΓ : 0 < GamTopG d := (hS10.2 (d.j + 1) (by omega) le_rfl).1
    positivity
  have hσJ : 0 < sigJ d := by
    unfold sigJ; exact lt_of_lt_of_le zero_lt_one (hS1.2.1 d.j le_rfl)
  have hcore := oldTermsG_le_core d hst hv
  have hScap := ScapG_le d hst hv
  set E := d.epsS * GamTopG d / LTopG d
  have hsε : d.epsS * (d.epsS * sAngG d) ≤ 1 / 64 := by
    have e1 : d.epsS * sAngG d ≤ 1 / 16 := by nlinarith only [hsA1, hεs4, hsA0, hεs]
    have e2 := mul_le_mul hεs4 e1 (by positivity) (by norm_num)
    linarith only [e2]
  have hCv2 : 1 ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
  have h0b : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * E * (sigJ d ^ 2 * sAngG d) := by positivity
  have h0c : 0 ≤ d.W.CW * frakSG d * (sigJ d ^ 2 * sAngG d) := by positivity
  have h0a : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d * (sigJ d ^ 2 * sAngG d) := by positivity
  have a2 := mul_le_mul_of_nonneg_left hScap
    (by positivity : 0 ≤ d.epsS * (sigJ d ^ 2 * sAngG d))
  have a3 := mul_le_mul_of_nonneg_right hsε h0c
  have a4 := mul_le_mul_of_nonneg_right hεs4 h0b
  have a5 := mul_le_mul_of_nonneg_right hCv2 h0c
  linarith only [hcore, a2, a3, a4, a5, h0a, h0b, h0c]

/-- In standing, `kLogCoef εs / LTopG ≥ 0`. -/
theorem muG_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.L.kLogCoef * d.epsS / LTopG d := by
  have h1 := hst.hL.kLogCoef_pos
  have h2 := hst.hεs
  have h3 := one_le_LTopG d hst
  positivity

/-- `GamTopG = sigJ sin sAngG`. -/
theorem GamTopG_eq (d : LeafData) : GamTopG d = sigJ d * Real.sin (sAngG d) := by rfl

/-- In standing, `ScapG ≤ 26 CW Cvth^2 εs frakSG`. -/
theorem ScapG_le_frak (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    ScapG d ≤ 26 * d.W.CW * d.W.Cvth ^ 2 * d.epsS * frakSG d := by
  have hj := hst.one_le
  have hW := hst.hW
  have hεs := hst.hεs
  have hC := hst.hCdef
  obtain ⟨hS1, _, hS3, hS4, _, _, _, _, hS9, hS10, _⟩ :=
    hst.hschedF (d.j + 1) (clockLaw_of d hst hC)
  dsimp only [LeafData.S] at hS1 hS3 hS4 hS9 hS10
  set σ := (Protocol.readout d.W d.P d.N1 d.k).sigma with hσ
  set s := tiltAlong d.P d.N1 d.k σ
  have hsigEq : ∀ kk : Fin (d.j + 1), (Frozen.ofStage d.cG.cap d.pd d.j).sig kk = σ (kk.val + 1)
    := by
    intro kk; change Readout.sigma d.pd kk.val = _; rw [hσ, Bridge.readout_sigma_succ]; rfl
  obtain ⟨hsA0, _, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hσpos : ∀ q : ℕ, q + 1 ≤ d.j + 1 → 0 < σ q := fun q hq ↦ lt_of_lt_of_le zero_lt_one
    (hS1.2.1 q hq)
  have hfr : frakSG d = s d.j * σ (d.j - 1) := rfl
  have hfr0 := frakSG_pos d hst
  unfold ScapG
  have hre : (∑ k : Fin (d.j + 1),
    if k < Fin.last d.j then 1 * OmCapG d k * ThTopG d k ^ 2 else 0) =
      ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0 := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    unfold OmCapG ThTopG
    by_cases hk : k.val < d.j - 1
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
          ite_eq_left (Fin.lt_def.2 (by simp; omega)), hv.OmOldHiA,
        hsigEq]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]; split_ifs <;> simp
  rw [hre]
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hzero : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero (fun kk _ ↦ by rw [ite_eq_right (by omega)])
    rw [hzero]
    have : 0 ≤ 26 * d.W.CW * d.W.Cvth ^ 2 * d.epsS * frakSG d := by positivity
    exact this
  have hsAsa : sAngG d = s (d.j + 1) := rfl
  have htail : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 → sAngG d ≤ d.epsS * s (kk.val + 2) := by
    intro kk hkk
    have h4 := hS4 (kk.val + 2) (d.j + 1) (by omega) (by omega) le_rfl
    have hmem : d.j + 1 ∈ Finset.Ioc (kk.val + 2) (d.j + 1) := by grind
    have hle : s (d.j + 1) ≤ ∑ l ∈ Finset.Ioc (kk.val + 2) (d.j + 1), s l :=
      Finset.single_le_sum (f := s) (fun l hl ↦ by
        have hl' := Finset.mem_Ioc.1 hl
        exact ((hS3.1 l (by omega) (by omega)).1).le) hmem
    rw [hsAsa]; exact hle.trans h4
  have hterm : ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      2 * d.W.CW * σ (kk.val + 1) * (oldTiltSum d.cG d.pd d.j kk + sAngG d) ^ 2 ≤
        (121 / 8 * d.W.CW * d.W.Cvth ^ 2 * d.epsS) * (σ (kk.val + 1) * s (kk.val + 2)) := by
    intro kk hkk
    obtain ⟨hΘ0, hΘ⟩ := oldTiltSum_le_lin d hst hv kk hkk
    have hσk := hσpos (kk.val + 1) (by omega)
    obtain ⟨hsk0, hskε, _⟩ := hS3.1 (kk.val + 2) (by omega) (by omega)
    have ht := htail kk hkk
    have hsum1 : oldTiltSum d.cG d.pd d.j kk + sAngG d ≤ 11 / 4 * d.W.Cvth * s (kk.val + 2) := by
      nlinarith only [hΘ, ht, hεs4, hsk0, hCv]
    have hsum0 : 0 ≤ oldTiltSum d.cG d.pd d.j kk + sAngG d := by linarith only [hΘ0, hsA0]
    have hsq : (oldTiltSum d.cG d.pd d.j kk + sAngG d) ^ 2 ≤
        (11 / 4 * d.W.Cvth * s (kk.val + 2)) ^ 2 := pow_le_pow_left₀ hsum0 hsum1 2
    have hsq2 : (11 / 4 * d.W.Cvth * s (kk.val + 2)) ^ 2 ≤
        121 / 16 * d.W.Cvth ^ 2 * (d.epsS * s (kk.val + 2)) := by
      have := mul_le_mul_of_nonneg_left hskε hsk0.le
      nlinarith only [this, sq_nonneg d.W.Cvth]
    have h0 : 0 ≤ 2 * d.W.CW * σ (kk.val + 1) := (mul_pos (mul_pos two_pos hCW) hσk).le
    have := mul_le_mul_of_nonneg_left (hsq.trans hsq2) h0
    nlinarith only [this]
  have hsum : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) ≤
      (121 / 8 * d.W.CW * d.W.Cvth ^ 2 * d.epsS) *
        (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) := by
    have h1 : (∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
        2 * d.W.CW * σ (k.val + 1) * (oldTiltSum d.cG d.pd d.j k + sAngG d) ^ 2 else 0) ≤
        ∑ k : Fin (d.j + 1), if k.val < d.j - 1 then
          (121 / 8 * d.W.CW * d.W.Cvth ^ 2 * d.epsS) * (σ (k.val + 1) * s (k.val + 2)) else 0 := by
      refine Finset.sum_le_sum (fun kk _ ↦ ?_)
      split_ifs with hkk
      · exact hterm kk hkk
      · exact le_rfl
    refine h1.trans (le_of_eq ?_)
    rw [sum_fin_lt_eq d.j (fun p ↦ (121 / 8 * d.W.CW * d.W.Cvth ^ 2 * d.epsS) *
      (σ (p + 1) * s (p + 2))), Finset.mul_sum]
  refine hsum.trans ?_
  have hM := mixed_sum_le hS9 hS10 hj2 (Nat.le_succ d.j) hεs.le
  have hM0 : 0 ≤ ∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2) :=
    Finset.sum_nonneg (fun p hp ↦ by
      have hp' := Finset.mem_range.1 hp
      exact (mul_pos (hσpos (p + 1) (by omega)) (hS3.1 (p + 2) (by omega) (by omega)).1).le)
  have h34 : (3 : ℝ) / 4 ≤ 1 - d.epsS := by linarith only [hεs4]
  have hσj1 := hσpos (d.j - 1) (by omega)
  have hsj : 0 < s d.j := (hS3.1 d.j hj2 (by omega)).1
  have hss0 : 0 ≤ s d.j * σ (d.j - 1) := (mul_pos hsj hσj1).le
  have hM2 : (∑ p ∈ Finset.range (d.j - 1), σ (p + 1) * s (p + 2)) ≤
      5 / 3 * (s d.j * σ (d.j - 1)) := by nlinarith
  rw [hfr]
  have c0 : 0 ≤ 121 / 8 * d.W.CW * d.W.Cvth ^ 2 * d.epsS := by positivity
  have h8 := mul_le_mul_of_nonneg_left hM2 c0
  have h9 : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * d.epsS * (s d.j * σ (d.j - 1)) := by positivity
  nlinarith only [h8, h9]

/-- In standing, `oldTermsG ≤ sigJ^2 sAngG (33 CW Cvth^2 frakSG)`. -/
theorem oldTermsG_le_frak (d : LeafData) (hst : GenStanding d) (hv : GrowthValues d) :
    oldTermsG d ≤ (sigJ d ^ 2 * sAngG d) * (33 * d.W.CW * d.W.Cvth ^ 2 * frakSG d) := by
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨hS1, _⟩ := hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  dsimp only [LeafData.S] at hS1
  obtain ⟨hsA0, _, hεs4⟩ := sAngG_window d hst
  have hCW : 0 < d.W.CW := by linarith only [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hW.Cvth_gt
  have hfr := frakSG_pos d hst
  have hσJ : 0 < sigJ d := by
    unfold sigJ; exact lt_of_lt_of_le zero_lt_one (hS1.2.1 d.j le_rfl)
  have hcore := oldTermsG_le_core d hst hv
  have hScap := ScapG_le_frak d hst hv
  have hε16 : d.epsS * d.epsS ≤ 1 / 16 := by nlinarith only [hεs4, hεs]
  have h0a : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * frakSG d * (sigJ d ^ 2 * sAngG d) := by positivity
  have a2 := mul_le_mul_of_nonneg_left hScap
    (by positivity : 0 ≤ d.epsS * (sigJ d ^ 2 * sAngG d))
  have a3 := mul_le_mul_of_nonneg_right hε16 h0a
  linarith only [hcore, a2, a3, h0a]

end RecoverGTop
end StageAux
end Skeleton
end AffineCore
