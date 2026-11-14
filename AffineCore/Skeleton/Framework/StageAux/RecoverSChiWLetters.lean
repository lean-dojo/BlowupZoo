/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.Numerics.Generic
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Framework.StageAux.RecoverSFrame
import AffineCore.Skeleton.Framework.StageAux.ChiWInputs
import AffineCore.Skeleton.Framework.StageAux.SteerLetterLin
import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWLettersW
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverBLowerRecN7

/-!
# The steer shear and covector budget from the letters

We prove `chiWLetterFacts_of_standing`: in standing, along a run without kick through the blend, the
letter formulas of `RecoverSChiWGlue` satisfy `ChiWLetterFacts` with the deviation `a1Of`. The
newest covector length at `t1` is within `kChi1 εs` of `1` (`steerChi1_window_of_standing`), the
frozen horizontal component `z1` is within `a1Of` of `sin sAngle` (`z1_dev_of_standing`), and the
tolerances `d1`, `d2`, `dKap`, `dC1` and the windows are small multiples of `εs` that fit inside the
recovered bands of the steer boxes (`chi_lower_endpoints`, `chi_upper_endpoints`). The `_val` lemmas
read off the steer box constants of the letters.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSChiWLetters

open Leaves Protocol Protocol.StageSetup BoxesGeneric RecoverSChiWGlue LemmaS SteerBoxesState
    OldStrainSteer

/-- In standing, along a run without kick, `chi1` is positive and lies in
`[chiLoR e^{-rhoTopDriftR}, chiHiR e^{rhoTopDriftR}]`. -/
private theorem steerChi1_rawWindow (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    0 < steerChi1 d.pd d.j ∧
    d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftR) ≤ steerChi1 d.pd d.j ∧
    steerChi1 d.pd d.j ≤ d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftR := by
  have ⟨hG, _, _, hpsol, hB⟩ := hP
  have hta := ta_mem_of_standing d hst
  obtain ⟨hΓ, -, -, -, -, ht1eq, -⟩ := clocks_of_standing d hst
  have ht1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rw [← ht1eq]
    have : 0 < 1 / (Readout.stageSetup d.pd d.j).inp.Gam := one_div_pos.2 hΓ
    linarith
  have hχ1 : 0 < steerChi1 d.pd d.j := steerChi1_pos_of_standing d hst hpsol (hta.1.trans ht1)
  have hchiLo : 0 < d.cG.box.chiLoR := hst.initBS.s_chiLo_pos
  have hj := hst.one_le
  have hBt1 := hB _ ⟨ht1, le_rfl⟩
  rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hj] at hBt1
  have hρ := ((Boxes.ofList_inRecovered _ _ _).1 hBt1).2 _ (spec_rhoDriftTopB_mem d.cB d.pd d.j)
  change -d.cB.rhoTopDriftR ≤
      Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
            ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (blendStart d.pd d.j) (Fin.last d.j) ∧
    Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
            ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (blendStart d.pd d.j) (Fin.last d.j) ≤
      d.cB.rhoTopDriftR at hρ
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, jj = j + 1 := ⟨jj - 1, by have := hst.one_le; simp at this; omega⟩
  dsimp only [LeafData.pd] at hG hρ hχ1 hchiLo ⊢
  have hrec := (BoxesGrowth.inRecovered_iff cG.box
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (j + 1)).P
    (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) (j + 1)) _).1 (hG _ hta)
  obtain ⟨-, -, -, -, -, hchiG, -⟩ := hrec
  exact ⟨hχ1, RecoverSFrame.chi1_window_of hchiLo hchiG hχ1 hρ⟩

/-- Arithmetic: a value in `[(1 - kG εs) e^{-bI εs}, (1 + 2 kG εs) e^{bI εs}]` lies within `kC1 εs`
of `1` when `2 (kG + kBD) ≤ kC1` and `(kG + kBD) εs ≤ 1/2`. -/
private theorem window_of_letters {χ kG bI kBD kC1 εs : ℝ} (hεs : 0 ≤ εs) (hkG : 0 ≤ kG)
    (hbI : 0 ≤ bI)
    (hbI_le : bI ≤ kBD) (hdom : 2 * (kG + kBD) ≤ kC1) (hsmall : (kG + kBD) * εs ≤ 1 / 2)
    (hlo : (1 - kG * εs) * Real.exp (-(bI * εs)) ≤ χ) (hhi : χ ≤ (1 + 2 * (kG * εs)) * Real.exp (bI
        * εs)) :
    1 - kC1 * εs ≤ χ ∧ χ ≤ 1 + kC1 * εs := by
  have ha : 0 ≤ kG * εs := mul_nonneg hkG hεs
  have hb : 0 ≤ bI * εs := mul_nonneg hbI hεs
  have hbB : bI * εs ≤ kBD * εs := mul_le_mul_of_nonneg_right hbI_le hεs
  have hc : 2 * (kG + kBD) * εs ≤ kC1 * εs := mul_le_mul_of_nonneg_right hdom hεs
  constructor
  · have h1 : 1 - bI * εs ≤ Real.exp (-(bI * εs)) := Real.one_sub_le_exp_neg _
    have h1a : 0 ≤ 1 - kG * εs := by nlinarith
    have h2 : (1 - kG * εs) * (1 - bI * εs) ≤ χ := le_trans (mul_le_mul_of_nonneg_left h1 h1a) hlo
    nlinarith
  · have h1 : 1 - bI * εs ≤ Real.exp (-(bI * εs)) := Real.one_sub_le_exp_neg _
    have hexp : Real.exp (bI * εs) * (1 - bI * εs) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (bI * εs)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have h3 : χ * (1 - bI * εs) ≤ 1 + 2 * (kG * εs) := by nlinarith
    nlinarith

/-- In standing, along a run without kick, `chi1` is positive and within `kChi1 εs` of `1`. -/
theorem steerChi1_window_of_standing (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    0 < steerChi1 d.pd d.j ∧
    1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j ∧ steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS := by
  obtain ⟨hχ1, hlo, hhi⟩ := steerChi1_rawWindow d hst hP
  have hG' : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have hG'' : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by rw [hst.hcGeq]; rfl
  have hB' : d.cB.rhoTopDriftR = blendInnerDrift d.W d.L * d.epsS := by rw [hst.hcBeq]; rfl
  rw [hG', hB'] at hlo
  rw [hG'', hB'] at hhi
  have hL := hst.hL
  have hIdef : blendInnerDrift d.W d.L =
      (d.L.kE23 + d.L.kE1) + (4 * d.W.Cvth + 8 * d.W.Cvth ^ 2) * d.L.kBlendPrev := rfl
  have hCv : 0 ≤ d.W.Cvth := (lt_trans zero_lt_one hst.hW.Cvth_gt).le
  have hI0 : 0 ≤ blendInnerDrift d.W d.L := StageLetters.blendInnerDrift_nonneg hst.hW hL
  have hI : blendInnerDrift d.W d.L ≤ d.L.kBlendDrift := by
    have h := hst.hDom.kBlendDrift_dom
    rw [hIdef]
    have := hL.kBlendPrev_pos.le; have := hL.kGrowthDrift_pos.le
    nlinarith
  exact ⟨hχ1, window_of_letters hst.hεs.le hL.kGrowthDrift_pos.le hI0 hI hst.hDom.kChi1_dom
    hst.hsmall.blend_chi1 hlo hhi⟩

/-- If `|φ - s| ≤ δ s` and `|χ - 1| ≤ η`, then `|χ sin φ / sin s - 1| ≤ η (1 + 2δ) + 2δ`. -/
private theorem entry_dev_estimate {χ φ s δ η : ℝ} (hs0 : 0 < s) (hsπ : s ≤ Real.pi / 2)
    (hδ : 0 ≤ δ) (hφ : |φ - s| ≤ δ * s) (hχ : |χ - 1| ≤ η) :
    |χ * Real.sin φ / Real.sin s - 1| ≤ η * (1 + 2 * δ) + 2 * δ := by
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])
  have h2 : s ≤ 2 * Real.sin s := by
    have h := Real.mul_le_sin hs0.le hsπ
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
    nlinarith [Real.pi_le_four, hsin]
  have hq : |Real.sin φ / Real.sin s - 1| ≤ 2 * δ := by
    rw [div_sub_one hsin.ne', abs_div, abs_of_pos hsin, div_le_iff₀ hsin]
    calc |Real.sin φ - Real.sin s| ≤ |φ - s| := Real.abs_sin_sub_sin_le φ s
      _ ≤ δ * s := hφ
      _ ≤ δ * (2 * Real.sin s) := mul_le_mul_of_nonneg_left h2 hδ
      _ = 2 * δ * Real.sin s := by ring
  have hq' : |Real.sin φ / Real.sin s| ≤ 1 + 2 * δ := by grind
  have hη : 0 ≤ η := (abs_nonneg _).trans hχ
  calc |χ * Real.sin φ / Real.sin s - 1|
      = |(χ - 1) * (Real.sin φ / Real.sin s) + (Real.sin φ / Real.sin s - 1)| := by ring_nf
    _ ≤ |(χ - 1) * (Real.sin φ / Real.sin s)| + |Real.sin φ / Real.sin s - 1| := abs_add_le _ _
    _ = |χ - 1| * |Real.sin φ / Real.sin s| + |Real.sin φ / Real.sin s - 1| := by rw [abs_mul]
    _ ≤ η * (1 + 2 * δ) + 2 * δ :=
        add_le_add (mul_le_mul hχ hq' (abs_nonneg _) hη) hq

/-- The deviation bound `kChi1 εs (1 + 2 kBlendDrift εs) + 2 kBlendDrift εs` for
`z1 / sin sAngle`. -/
def a1Of (d : LeafData) : ℝ :=
  d.L.kChi1 * d.epsS * (1 + 2 * (d.L.kBlendDrift * d.epsS)) + 2 * (d.L.kBlendDrift * d.epsS)

/-- In standing, `a1Of ≥ 0`. -/
private theorem a1Of_nonneg (d : LeafData) (hst : GenStanding d) : 0 ≤ a1Of d := by
  unfold a1Of
  have := hst.hεs.le; have := hst.hL.kChi1_pos.le; have := hst.hL.kBlendDrift_pos.le
  positivity

/-- In standing, `a1Of ≤ 2 (kChi1 + kBlendDrift) εs`. -/
private theorem a1Of_le (d : LeafData) (hst : GenStanding d) :
    a1Of d ≤ 2 * (d.L.kChi1 + d.L.kBlendDrift) * d.epsS := by
  unfold a1Of
  have hε := hst.hεs.le
  have h1 := hst.hL.kChi1_pos.le
  have h2 := hst.hL.kBlendDrift_pos.le
  have hs : (d.L.kGrowthDrift + d.L.kBlendDrift) * d.epsS ≤ 1 / 2 := hst.hsmall.blend_chi1
  have h3 := hst.hL.kGrowthDrift_pos.le
  have hb : d.L.kBlendDrift * d.epsS ≤ 1 / 2 := by nlinarith
  nlinarith [mul_nonneg h1 hε, mul_nonneg h2 hε]

/-- In standing, along a run without kick, `|z1 / sin sAngle - 1| ≤ a1Of`. -/
private theorem z1_dev_of_standing (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    |(Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th /
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle - 1| ≤ a1Of d := by
  have ⟨_, _, _, _, hB⟩ := hP
  obtain ⟨hχ1, hlo, hhi⟩ := steerChi1_window_of_standing d hst hP
  obtain ⟨hΓ, -, -, -, -, ht1eq, -⟩ := clocks_of_standing d hst
  have ht1 : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by
    rw [← ht1eq]
    have : 0 < 1 / (Readout.stageSetup d.pd d.j).inp.Gam := one_div_pos.2 hΓ
    linarith
  have hBt1 := hB _ ⟨ht1, le_rfl⟩
  rw [Leaves.BlendTopAmplitudeLowerStatement.recordOf_bBoxes_eq_bl7 d d.pd hst.one_le] at hBt1
  have hφ := ((Boxes.ofList_inRecovered _ _ _).1 hBt1).2 _ (spec_phiTopB_mem d.cB d.pd d.j)
  change d.cB.phiTopLoR * tiltScaleAt d.pd d.j ≤
      tiltIdx (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) ∧
    tiltIdx (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) ≤
      d.cB.phiTopHiR * tiltScaleAt d.pd d.j at hφ
  have hpLo : d.cB.phiTopLoR = 1 - d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  have hpHi : d.cB.phiTopHiR = 1 + d.L.kBlendDrift * d.epsS := by rw [hst.hcBeq]; rfl
  rw [hpLo, hpHi] at hφ
  set y := (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
    ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
  set φ := tiltIdx (Readout.stageSetup d.pd d.j).P y (Fin.last d.j)
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) ≠ 0 := by
    intro h0
    have : steerChi1 d.pd d.j = 0 := by
      change ‖Readings.zeta (Readout.stageSetup d.pd d.j).P y (Fin.last d.j)‖ = 0
      rw [h0, norm_zero]
    exact hχ1.ne' this
  have hz1 : (Readout.stageSetup d.pd d.j).z1 d.pd.pr d.pd.th = steerChi1 d.pd d.j * Real.sin φ :=
      by
    have h := SteerAlong.sin_tiltTop_eq (Readout.stageSetup d.pd d.j).P y hζ
    have hφ' : φ = SteerAlong.tiltTop (Readout.stageSetup d.pd d.j).P y := rfl
    rw [hφ', h]
    change Readings.zeta (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) 0 = _
    have hn : ‖Readings.zeta (Readout.stageSetup d.pd d.j).P y (Fin.last d.j)‖ ≠ 0 :=
      norm_ne_zero_iff.2 hζ
    rw [show steerChi1 d.pd d.j = ‖Readings.zeta (Readout.stageSetup d.pd d.j).P y (Fin.last d.j)‖
      from rfl, mul_div_cancel₀ _ hn]
  rw [hz1]
  have hs0 : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt d.j le_rfl
  have hsε : tiltScaleAt d.pd d.j ≤ d.epsS := SteerCoreBudgets.tiltScale_le_eps d hst
  have hsπ : tiltScaleAt d.pd d.j ≤ Real.pi / 2 := by
    have := hst.hsmall.epss_le_half
    linarith [Real.pi_gt_three]
  have hδ : 0 ≤ d.L.kBlendDrift * d.epsS := mul_nonneg hst.hL.kBlendDrift_pos.le hst.hεs.le
  have hφs : |φ - tiltScaleAt d.pd d.j| ≤ d.L.kBlendDrift * d.epsS * tiltScaleAt d.pd d.j := by
    grind
  have hχ : |steerChi1 d.pd d.j - 1| ≤ d.L.kChi1 * d.epsS := by grind
  exact entry_dev_estimate hs0 hsπ hδ hφs hχ

/-- In standing, `Cphi > 0`. -/
private theorem Cphi_pos (d : LeafData) (hst : GenStanding d) : 0 < d.W.Cphi := by
  have h := hst.hsmall.phi_steer_env.1
  have h1 : 0 < d.P.cLam * d.P.H2 := mul_pos hst.hP.cLam_pos (lt_of_lt_of_le zero_lt_one
      hst.hP.one_le_H2)
  have h2 : 0 ≤ d.L.kPhiSteer * d.epsS := mul_nonneg hst.hL.kPhiSteer_pos.le hst.hεs.le
  linarith

/-- In standing, `chiRatLoA = 1/2`. -/
private theorem chiRatLoA_val (d : LeafData) (hst : GenStanding d) : d.cS.chiRatLoA = 1 / 2 := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `chiRatHiA = 2`. -/
private theorem chiRatHiA_val (d : LeafData) (hst : GenStanding d) : d.cS.chiRatHiA = 2 := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `chiRatLoR = 1 - kChi εs`. -/
private theorem chiRatLoR_val (d : LeafData) (hst : GenStanding d) :
    d.cS.chiRatLoR = 1 - d.L.kChi * d.epsS := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `chiRatHiR = 3/2 + kChi εs`. -/
private theorem chiRatHiR_val (d : LeafData) (hst : GenStanding d) :
    d.cS.chiRatHiR = 3 / 2 + d.L.kChi * d.epsS := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `chiSharpLoR = 1 - kChi εs`. -/
private theorem chiSharpLoR_val (d : LeafData) (hst : GenStanding d) :
    d.cS.chiSharpLoR = 1 - d.L.kChi * d.epsS := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `chiSharpHiR = 3/2 + kChi εs`. -/
private theorem chiSharpHiR_val (d : LeafData) (hst : GenStanding d) :
    d.cS.chiSharpHiR = 3 / 2 + d.L.kChi * d.epsS := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `phiTopVarpiA = 2 (Cphi + Cvth)`. -/
private theorem phiTopVarpiA_val (d : LeafData) (hst : GenStanding d) :
    d.cS.phiTopVarpiA = 2 * (d.W.Cphi + d.W.Cvth) := by
  rw [hst.hcSeq]
  rfl

/-- In standing, `phiTopSA = 2 Cvth`. -/
private theorem phiTopSA_val (d : LeafData) (hst : GenStanding d) :
    d.cS.phiTopSA = 2 * d.W.Cvth := by
  rw [hst.hcSeq]
  rfl

/-- In standing, the assumed drift band of `rho` of the layer below the newest is
`2 (kRhoIncr + 2 kRhoRate CT) εs`. -/
private theorem rhoDriftPrevA_val (d : LeafData) (hst : GenStanding d) :
    d.cS.carried.rhoDriftPrevA = 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) := by
      rw [hst.hcSeq]
      rfl

/-- In standing, `aPrevTolA = 2 steerAPrevTol`. -/
private theorem aPrevTolA_val (d : LeafData) (hst : GenStanding d) : d.cS.carried.aPrevTolA = 2 *
    steerAPrevTol d.W d.L d.epsS := by
  rw [hst.hcSeq]
  rfl

/-- In standing, the recovered blend band for the previous vorticity is `kBlendPrev εs`. -/
private theorem omPrevR_blend_val (d : LeafData) (hst : GenStanding d) :
    d.cB.omPrevR = d.L.kBlendPrev * d.epsS := by
  rw [hst.hcBeq]
  rfl

/-- In standing, eight linear letter terms times `εs` are at most `1/8`. -/
private theorem smalls (d : LeafData) (hst : GenStanding d) :
    d.L.aPrevLin d.W * d.epsS ≤ 1 / 8 ∧ d.L.dKapLin d.W * d.epsS ≤ 1 / 8 ∧
    StageLetters.d2Lin d.W d.P * d.epsS ≤ 1 / 8 ∧ d.L.kE4 * d.epsS ≤ 1 / 8 ∧
    d.L.kChi1 * d.epsS ≤ 1 / 8 ∧ 4 * d.L.wTLin d.W d.P * d.epsS ≤ 1 / 8 ∧
    6 * d.L.kE23 * d.epsS ≤ 1 / 8 ∧ d.W.Cvth ^ 2 * d.epsS ≤ 1 / 8 := by
  have h := hst.hsmall.chiW_small
  have hε := hst.hεs.le
  have hL := hst.hL
  have hW := hst.hW
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have h1 : 0 ≤ d.L.aPrevLin d.W := by
    unfold StageLetters.aPrevLin; have := hL.kEpsA_pos.le; have := hL.kARate_pos.le; positivity
  have h2 : 0 ≤ d.L.dKapLin d.W := by
    unfold StageLetters.dKapLin; have := hL.kRhoIncr_pos.le; have := hL.kRhoRate_pos.le; positivity
  have h3 : 0 ≤ StageLetters.d2Lin d.W d.P := by
    unfold StageLetters.d2Lin; have := hst.hP.cLam_pos.le; have := hst.hP.one_le_H2; positivity
  have h4 := hL.kE4_pos.le
  have h5 := hL.kChi1_pos.le
  have h6 : 0 ≤ d.L.wTLin d.W d.P := by
    unfold StageLetters.wTLin; have := hL.kBlendPrev_pos.le; positivity
  have h7 := hL.kE23_pos.le
  have h8 := hL.kEpsA_pos.le
  have h9 : 0 ≤ d.L.kARate * d.W.CT := mul_nonneg hL.kARate_pos.le hCT
  have hCv2 : 0 ≤ d.W.Cvth ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg h1 hε, mul_nonneg h2 hε,
    mul_nonneg h3 hε, mul_nonneg h4 hε, mul_nonneg h5 hε, mul_nonneg h6 hε, mul_nonneg h7 hε,
    mul_nonneg h8 hε, mul_nonneg h9 hε, mul_nonneg hCv2 hε]

/-- In standing, `0 ≤ aPrevTolA ≤ aPrevLin εs` and `aPrevTolA ≤ 1`. -/
private theorem aPrevTolA_bounds (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cS.carried.aPrevTolA ∧ d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS ∧
    d.cS.carried.aPrevTolA ≤ 1 := by
  have hval := aPrevTolA_val d hst
  have hε := hst.hεs.le
  have hL := hst.hL
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
  have hb0 : 0 ≤ blendAPrevTol d.W d.L d.epsS := by
    unfold blendAPrevTol growthAPrevTol
    have := hL.kClock_pos.le; have := hL.kRhoIncr_pos.le; have := hL.kARate_pos.le; positivity
  have hb : blendAPrevTol d.W d.L d.epsS ≤ d.L.kEpsA * d.epsS := by
    unfold blendAPrevTol growthAPrevTol
    have h := hst.hDom.kEpsA_dom2
    have := hL.kARate_pos.le
    nlinarith [mul_nonneg (mul_nonneg hL.kARate_pos.le hCT) hε]
  have hc0 : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by have := hL.kARate_pos.le; positivity
  have hc : d.L.kARate * d.W.CT * d.epsS ≤ 1 / 4 := by
    have := hst.hsmall.aSteer_small; nlinarith [mul_nonneg hL.kEpsA_pos.le hε]
  have hbq : d.L.kEpsA * d.epsS ≤ 1 / 4 := by
    have := hst.hsmall.aSteer_small; nlinarith
  have hexp := Numerics.exp_le_one_add_two_mul hc0 (by linarith)
  have hst1 : steerAPrevTol d.W d.L d.epsS ≤ d.L.kEpsA * d.epsS + 5 / 2 * (d.L.kARate * d.W.CT *
      d.epsS) := by
    unfold steerAPrevTol
    have h1 : (1 + blendAPrevTol d.W d.L d.epsS) * Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤
        (1 + blendAPrevTol d.W d.L d.epsS) * (1 + 2 * (d.L.kARate * d.W.CT * d.epsS)) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    nlinarith
  refine ⟨?_, ?_, hst.boxFacts.strictS.aPrevTolA_lt_one.le⟩
  · rw [hval]; unfold steerAPrevTol; nlinarith [Real.add_one_le_exp (d.L.kARate * d.W.CT * d.epsS)]
  rw [hval]
  unfold StageLetters.aPrevLin
  nlinarith

/-- In standing, `0 ≤ dKap ≤ dKapLin εs` and `dKap ≤ 1/8`. -/
private theorem dKap_bounds (d : LeafData) (hst : GenStanding d) :
    0 ≤ dKap d.cS ∧ dKap d.cS ≤ d.L.dKapLin d.W * d.epsS ∧ dKap d.cS ≤ 1 / 8 := by
  have hval := rhoDriftPrevA_val d hst
  have hε := hst.hεs.le
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
  have h0 : 0 ≤ d.cS.carried.rhoDriftPrevA := by
    rw [hval]; have := hst.hL.kRhoIncr_pos.le; have := hst.hL.kRhoRate_pos.le; positivity
  have h1 : d.cS.carried.rhoDriftPrevA ≤ 1 / 2 := by
    rw [hval]
    have := hst.hsmall.rhoSteer_small
    linarith
  obtain ⟨hk0, hk1⟩ := SteerLetterLin.dKap_window d.cS h0 h1
  have hlin : 2 * d.cS.carried.rhoDriftPrevA = d.L.dKapLin d.W * d.epsS := by
    rw [hval]; unfold StageLetters.dKapLin; ring
  have h8 := (smalls d hst).2.1
  exact ⟨hk0, hk1.trans (le_of_eq hlin), by linarith [hk1.trans (le_of_eq hlin)]⟩

/-- In standing, `d2Of` is nonnegative, at most `d2Lin εs^2` and `d2Lin εs`, and below
`c2Lo / (chiRatHiA chi1)`. -/
private theorem d2_bounds (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    0 ≤ d2Of d (ZhiOf d) ∧ d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS ^ 2 ∧
    d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS ∧
    d2Of d (ZhiOf d) ≤ c2Lo d.cS / (d.cS.chiRatHiA * steerChi1 d.pd d.j) := by
  obtain ⟨hχ0, hχlo, hχhi⟩ := steerChi1_window_of_standing d hst hP
  have hz := z1_dev_of_standing d hst hP
  obtain ⟨ha0, haA, ha1⟩ := aPrevTolA_bounds d hst
  obtain ⟨hk0, _, hk8⟩ := dKap_bounds d hst
  obtain ⟨hsA, hsK, hsD, -, hsC1, -, -, _⟩ := smalls d hst
  obtain ⟨_, hΛ, _, hκ₀, _, -, -⟩ := clocks_of_standing d hst
  have hε := hst.hεs.le
  have hε2 : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hs0 : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt d.j le_rfl
  have hsε : tiltScaleAt d.pd d.j ≤ d.epsS := SteerCoreBudgets.tiltScale_le_eps d hst
  have hLam0 := (SteerCoreBudgets.inp_Lam_pos d hst).le
  have hϖ0 : 0 ≤ varpiAt d.pd d.j := by rw [ChiWInputs.varpi_eq]; exact mul_nonneg hLam0 hs0.le
  have hϖ : varpiAt d.pd d.j ≤ d.epsS := ChiWInputs.varpi_le_eps d hst
  have hCv : 0 ≤ d.W.Cvth := (lt_trans zero_lt_one hst.hW.Cvth_gt).le
  have hCp : 0 ≤ d.W.Cphi := (Cphi_pos d hst).le
  have hcL : 0 ≤ d.P.cLam := hst.hP.cLam_pos.le
  have hH2 : 0 ≤ d.P.H2 := le_trans zero_le_one hst.hP.one_le_H2
  have ha10 := a1Of_nonneg d hst
  have ha1le : a1Of d ≤ 2 := by
    have h := a1Of_le d hst
    have h1 := hst.hsmall.halfChi1
    have h2 := hst.hsmall.blend_chi1
    have h3 := mul_nonneg hst.hL.kGrowthDrift_pos.le hε
    nlinarith only [h, h1, h2, h3]
  have haA8 : d.cS.carried.aPrevTolA ≤ 1 / 8 := haA.trans hsA
  have hχ78 : 7 / 8 ≤ steerChi1 d.pd d.j := by linarith only [hχlo, hsC1]
  have hχ98 : steerChi1 d.pd d.j ≤ 9 / 8 := by linarith only [hχhi, hsC1]
  obtain ⟨hθ0, hθ⟩ := RecoverSChiWLettersW.thetaA_le d hst
  have hchi1abs : |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| = steerChi1 d.pd d.j :=
      abs_of_pos hχ0
  have hM := SteerLetterLin.Zhi_div_le (χ₁ := (Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th)
    (H2 := d.P.H2) hκ₀ hz (ChiWInputs.lamMax_eq d hst) (mul_nonneg hcL hLam0)
  have hM0 : 0 ≤ max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) :=
    le_trans (by linarith only [ha10]) (le_max_left _ _)
  have hχhalf : 0 < d.cS.chiRatLoA * steerChi1 d.pd d.j := by rw [chiRatLoA_val d hst]; positivity
  have haA1 : 0 ≤ 1 + d.cS.carried.aPrevTolA := by linarith only [ha0]
  have hshape := SteerLetterLin.d2_shape_le (Z := ZhiOf d) (κt := dKap d.cS)
    (φ := d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j)
    haA1 hκ₀ hχhalf hM hM0 hθ0 le_rfl
  have hZ0 : 0 ≤ ZhiOf d := le_trans (abs_nonneg _) (le_max_left _ _)
  have hd20 : 0 ≤ d2Of d (ZhiOf d) := by
    unfold d2Of
    exact div_nonneg (mul_nonneg haA1 (add_nonneg (mul_nonneg hZ0 (by positivity))
      (mul_nonneg (mul_nonneg (by linarith only [hk0]) hκ₀.le) (by positivity)))) (mul_nonneg hκ₀.le
          hχhalf.le)
  have hφ0 : 0 ≤ d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j := by
    rw [phiTopVarpiA_val d hst, phiTopSA_val d hst]; positivity
  have hφle : d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j ≤
      2 * (d.W.Cphi + 2 * d.W.Cvth) * d.epsS := by
    rw [phiTopVarpiA_val d hst, phiTopSA_val d hst]
    have h1 := mul_le_mul_of_nonneg_left hϖ (add_nonneg hCp hCv)
    have h2 := mul_le_mul_of_nonneg_left hsε hCv
    linarith only [h1, h2]
  have hLs : (Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j = varpiAt d.pd d.j :=
    (ChiWInputs.varpi_eq d).symm
  have hθ2 : thetaA d.cS d.pd d.j ^ 2 ≤ (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 :=
      pow_le_pow_left₀ hθ0 hθ 2
  have hs2 : tiltScaleAt d.pd d.j ^ 2 ≤ d.epsS ^ 2 := pow_le_pow_left₀ hs0.le hsε 2
  have hterm1 : (1 + a1Of d) * (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 ≤ 27 * d.W.Cvth ^ 2 *
      d.epsS ^ 2 := by
    have heq : (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 = 9 * d.W.Cvth ^ 2 * tiltScaleAt d.pd d.j ^
        2 := by linarith
    rw [heq]
    have h1 : 9 * d.W.Cvth ^ 2 * tiltScaleAt d.pd d.j ^ 2 ≤ 9 * d.W.Cvth ^ 2 * d.epsS ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have h2 : 1 + a1Of d ≤ 3 := by linarith only [ha1le]
    calc (1 + a1Of d) * (9 * d.W.Cvth ^ 2 * tiltScaleAt d.pd d.j ^ 2)
        ≤ 3 * (9 * d.W.Cvth ^ 2 * d.epsS ^ 2) := mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ = 27 * d.W.Cvth ^ 2 * d.epsS ^ 2 := by ring
  have hterm2 : d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j * d.P.H2 *
      (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 ≤ (27 / 2) * (d.P.cLam * d.P.H2) * d.W.Cvth ^ 2 *
          d.epsS ^ 2 := by
    have hχ32 : steerChi1 d.pd d.j ≤ 3 / 2 := by linarith only [hχ98]
    have h1 : (Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j * tiltScaleAt d.pd d.j ≤
        d.epsS * d.epsS := by
      rw [hLs]; exact mul_le_mul hϖ hsε hs0.le hε
    have h3 : 0 ≤ (Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j * tiltScaleAt d.pd
        d.j := by positivity
    calc d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j * d.P.H2 *
          (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2
        = 9 * (d.P.cLam * d.P.H2 * d.W.Cvth ^ 2) * steerChi1 d.pd d.j *
            ((Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j * tiltScaleAt d.pd d.j) :=
                by linarith
      _ ≤ 9 * (d.P.cLam * d.P.H2 * d.W.Cvth ^ 2) * (3 / 2) * (d.epsS * d.epsS) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hχ32 (by positivity)) h1 h3 (by positivity)
      _ = (27 / 2) * (d.P.cLam * d.P.H2) * d.W.Cvth ^ 2 * d.epsS ^ 2 := by ring
  have hM1 : max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) ≤
      (1 + a1Of d) + d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j * d.P.H2
          := by
    rw [hchi1abs]
    have hx : 0 ≤ d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j * d.P.H2 :=
        by positivity
    exact max_le (by linarith only [hx]) (by linarith only [ha10])
  have hMθ : max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) * thetaA d.cS d.pd d.j ^ 2 ≤
      (27 + (27 / 2) * (d.P.cLam * d.P.H2)) * d.W.Cvth ^ 2 * d.epsS ^ 2 := by
    have h1 := mul_le_mul hM1 hθ2 (sq_nonneg _) (by linarith only [hM0, hM1])
    have heq : ((1 + a1Of d) + d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j
        * d.P.H2) *
        (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 = (1 + a1Of d) * (3 * d.W.Cvth * tiltScaleAt d.pd
            d.j) ^ 2 +
        d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * steerChi1 d.pd d.j * d.P.H2 *
          (3 * d.W.Cvth * tiltScaleAt d.pd d.j) ^ 2 := by ring
    rw [heq] at h1
    linarith only [h1, hterm1, hterm2]
  have hφterm : (1 + dKap d.cS) * ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA *
      tiltScaleAt d.pd d.j) ^ 2 / 2) ≤
      (9 / 4) * (d.W.Cphi + 2 * d.W.Cvth) ^ 2 * d.epsS ^ 2 := by
    have hφ2 := pow_le_pow_left₀ hφ0 hφle 2
    have heq : (2 * (d.W.Cphi + 2 * d.W.Cvth) * d.epsS) ^ 2 = 4 * (d.W.Cphi + 2 * d.W.Cvth) ^ 2 *
        d.epsS ^ 2 := by linarith
    rw [heq] at hφ2
    have h98 : 1 + dKap d.cS ≤ 9 / 8 := by linarith only [hk8]
    have h0 : 0 ≤ (d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd d.j) ^ 2
        / 2 := by positivity
    calc (1 + dKap d.cS) * ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd
        d.j) ^ 2 / 2)
        ≤ (9 / 8) * (4 * (d.W.Cphi + 2 * d.W.Cvth) ^ 2 * d.epsS ^ 2 / 2) :=
          mul_le_mul h98 (by linarith only [hφ2]) h0 (by norm_num)
      _ = (9 / 4) * (d.W.Cphi + 2 * d.W.Cvth) ^ 2 * d.epsS ^ 2 := by ring
  have hD0 : 0 ≤ StageLetters.d2Lin d.W d.P := by unfold StageLetters.d2Lin; positivity
  have hε2n : 0 ≤ d.epsS ^ 2 := sq_nonneg _
  have hin0 : 0 ≤ max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) * (thetaA d.cS d.pd d.j ^ 2 /
          2) +
      (1 + dKap d.cS) * ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd
          d.j) ^ 2 / 2) := by positivity
  have hsq : 4 * d.W.Cvth ^ 2 ≤ (d.W.Cphi + 2 * d.W.Cvth) ^ 2 := by
    nlinarith only [mul_nonneg hCp hCv, sq_nonneg d.W.Cphi]
  have hd2Lin : ((27 / 2 + (27 / 4) * (d.P.cLam * d.P.H2)) * d.W.Cvth ^ 2 +
      (9 / 4) * (d.W.Cphi + 2 * d.W.Cvth) ^ 2) * (9 / 8) ≤ StageLetters.d2Lin d.W d.P * (1 / 2 * (7
          / 8)) := by
    unfold StageLetters.d2Lin
    have hp : 0 ≤ d.P.cLam * d.P.H2 * d.W.Cvth ^ 2 := by positivity
    linarith only [hsq, hp, sq_nonneg d.W.Cvth]
  have hrhs : (1 + d.cS.carried.aPrevTolA) * (max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd
      d.j).inp.Lam *
      |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) * (thetaA d.cS d.pd d.j ^ 2 /
          2) +
      (1 + dKap d.cS) * ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt d.pd
          d.j) ^ 2 / 2)) /
      (d.cS.chiRatLoA * steerChi1 d.pd d.j) ≤ StageLetters.d2Lin d.W d.P * d.epsS ^ 2 := by
    have hχhalf' : (0 : ℝ) < 1 / 2 * steerChi1 d.pd d.j := by positivity
    rw [chiRatLoA_val d hst, div_le_iff₀ hχhalf']
    calc (1 + d.cS.carried.aPrevTolA) * (max (1 + a1Of d) (d.P.cLam * (Readout.stageSetup d.pd
        d.j).inp.Lam *
          |(Readout.stageSetup d.pd d.j).chi1 d.pd.pr d.pd.th| * d.P.H2) * (thetaA d.cS d.pd d.j ^ 2
              / 2) +
          (1 + dKap d.cS) * ((d.cS.phiTopVarpiA * varpiAt d.pd d.j + d.cS.phiTopSA * tiltScaleAt
              d.pd d.j) ^ 2 / 2))
        ≤ (9 / 8) * (((27 / 2 + (27 / 4) * (d.P.cLam * d.P.H2)) * d.W.Cvth ^ 2 +
            (9 / 4) * (d.W.Cphi + 2 * d.W.Cvth) ^ 2) * d.epsS ^ 2) :=
          mul_le_mul (by linarith only [haA8]) (by linarith only [hMθ, hφterm]) hin0 (by norm_num)
      _ = (((27 / 2 + (27 / 4) * (d.P.cLam * d.P.H2)) * d.W.Cvth ^ 2 +
            (9 / 4) * (d.W.Cphi + 2 * d.W.Cvth) ^ 2) * (9 / 8)) * d.epsS ^ 2 := by ring
      _ ≤ (StageLetters.d2Lin d.W d.P * (1 / 2 * (7 / 8))) * d.epsS ^ 2 :=
          mul_le_mul_of_nonneg_right hd2Lin hε2n
      _ = StageLetters.d2Lin d.W d.P * d.epsS ^ 2 * (1 / 2 * (7 / 8)) := by ring
      _ ≤ StageLetters.d2Lin d.W d.P * d.epsS ^ 2 * (1 / 2 * steerChi1 d.pd d.j) :=
          mul_le_mul_of_nonneg_left (by linarith only [hχ78]) (mul_nonneg hD0 hε2n)
  have hmain : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS ^ 2 := by
    unfold d2Of
    exact hshape.trans hrhs
  refine ⟨hd20, hmain, hmain.trans ?_, hmain.trans ?_⟩
  · have := mul_le_mul_of_nonneg_left hε2 (mul_nonneg hD0 hε)
    nlinarith only [this, mul_nonneg hD0 hε]
  · rw [chiRatHiA_val d hst]
    have hc2 := SteerLetterLin.c2Lo_ge d.cS ha1
    have hρ : d.cS.carried.rhoDriftPrevA ≤ 1 / 16 := by
      rw [rhoDriftPrevA_val d hst]
      unfold StageLetters.dKapLin at hsK
      linarith only [hsK]
    have hc2' : (7 / 8) * (15 / 16) ≤ c2Lo d.cS := by
      have h1 : (7 / 8 : ℝ) ≤ 1 - d.cS.carried.aPrevTolA := by linarith only [haA8]
      have h2 : (15 / 16 : ℝ) ≤ 1 - d.cS.carried.rhoDriftPrevA := by linarith only [hρ]
      have := mul_le_mul h1 h2 (by norm_num) (by linarith only [haA8])
      linarith only [this, hc2]
    have hDε : StageLetters.d2Lin d.W d.P * d.epsS ^ 2 ≤ 1 / 16 := by
      have := mul_le_mul hsD hε2 hε (by norm_num)
      nlinarith only [this]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hDε, hc2', hχ98, hχ0, mul_nonneg hD0 hε2n]

/-- In standing, `a1Of ≤ kE4 εs`. -/
private theorem a1_le_kE4 (d : LeafData) (hst : GenStanding d) : a1Of d ≤ d.L.kE4 * d.epsS :=
  (a1Of_le d hst).trans (mul_le_mul_of_nonneg_right hst.hDom.kE4_dom2 hst.hεs.le)

/-- In standing with `0 < chi1 ≤ 9/8`, `d1Of` is nonnegative and at most `36 CW Cvth εs` and
`4 kE23 εs`. -/
private theorem d1_bounds (d : LeafData) (hst : GenStanding d)
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχ98 : steerChi1 d.pd d.j ≤ 9 / 8) :
    0 ≤ d1Of d ∧ d1Of d ≤ 36 * d.W.CW * d.W.Cvth * d.epsS ∧ d1Of d ≤ 4 * d.L.kE23 * d.epsS := by
  have hE := ChiWInputs.E2hiSt_div_Gam_le d hst
  obtain ⟨hΓ, -⟩ := clocks_of_standing d hst
  have hCv : 0 ≤ d.W.Cvth := (lt_trans zero_lt_one hst.hW.Cvth_gt).le
  have hε := hst.hεs.le
  have hvO : d.cS.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcSeq]; rfl
  have hvT := ChiWInputs.vthTopHiA_steer_ofLetters d hst
  have hE0 : 0 ≤ E2hiSt d.cS d.pd d.j := by
    unfold E2hiSt
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · refine mul_nonneg (mul_nonneg (omOldMax_nonneg _) (abs_nonneg _)) (Finset.sum_nonneg fun l _
        ↦ ?_)
      split_ifs
      · unfold relTiltHi
        have hl : 0 ≤ tiltScaleAt d.pd l := (hst.boxFacts.scales.tilt l (Nat.lt_succ_iff.1
            l.isLt)).le
        split_ifs with hlj
        · rw [hvT]; have : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt d.j
              le_rfl; positivity
        · rw [hvO]; positivity
      · exact le_rfl
    · exact le_rfl
  have hq0 : 0 ≤ E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam := div_nonneg hE0
      hΓ.le
  have hval : d1Of d = 2 * steerChi1 d.pd d.j * (E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd
      d.j).inp.Gam) := by
    unfold d1Of; rw [chiRatHiA_val d hst]; ring
  rw [hval]
  have hdom := hst.hDom.kE23_dom
  refine ⟨by positivity, ?_, ?_⟩
  · calc 2 * steerChi1 d.pd d.j * (E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam)
        ≤ 2 * (9 / 8) * (16 * d.W.CW * d.W.Cvth * d.epsS) :=
          mul_le_mul (by linarith only [hχ98]) hE hq0 (by norm_num)
      _ = 36 * d.W.CW * d.W.Cvth * d.epsS := by ring
  · calc 2 * steerChi1 d.pd d.j * (E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam)
        ≤ 2 * (9 / 8) * (16 * d.W.CW * d.W.Cvth * d.epsS) :=
          mul_le_mul (by linarith only [hχ98]) hE hq0 (by norm_num)
      _ = (18 / 5) * (10 * d.W.CW * d.W.Cvth) * d.epsS := by ring
      _ ≤ (18 / 5) * d.L.kE23 * d.epsS := by nlinarith
      _ ≤ 4 * d.L.kE23 * d.epsS := by nlinarith only [mul_nonneg hst.hL.kE23_pos.le hε]

/-- In standing, `dC1` is nonnegative, at most `dKapLin εs + 81/16 Cvth^2 εs tiltScale`, and at most
`1/2`. -/
private theorem dC1_bounds (d : LeafData) (hst : GenStanding d) :
    0 ≤ dC1 d.cS d.pd d.j ∧
    dC1 d.cS d.pd d.j ≤ d.L.dKapLin d.W * d.epsS + (81 / 16) * (d.W.Cvth ^ 2 * d.epsS) * tiltScaleAt
        d.pd d.j ∧
    dC1 d.cS d.pd d.j ≤ 1 / 2 := by
  obtain ⟨hk0, hkA, hk8⟩ := dKap_bounds d hst
  obtain ⟨hθ0, hθ⟩ := RecoverSChiWLettersW.thetaA_le d hst
  obtain ⟨-, -, -, -, -, -, -, hsCv⟩ := smalls d hst
  have hs0 : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt d.j le_rfl
  have hsε : tiltScaleAt d.pd d.j ≤ d.epsS := SteerCoreBudgets.tiltScale_le_eps d hst
  have hε2 : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hθ2 : thetaA d.cS d.pd d.j ^ 2 ≤ 9 * d.W.Cvth ^ 2 * tiltScaleAt d.pd d.j ^ 2 := by nlinarith
  have hθ2' : thetaA d.cS d.pd d.j ^ 2 ≤ 9 * (d.W.Cvth ^ 2 * d.epsS) * tiltScaleAt d.pd d.j := by
    nlinarith
  have hθsmall : thetaA d.cS d.pd d.j ^ 2 ≤ 9 / 16 := by nlinarith
  unfold dC1
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith only [hkA, hk8, hk0, hθ2', sq_nonneg (thetaA d.cS d.pd d.j)]
  · nlinarith only [hk8, hk0, hθsmall, sq_nonneg (thetaA d.cS d.pd d.j)]

/-- `chilodOf` written with the full steer length. -/
private theorem chilod_eq (d : LeafData) (a : ℝ) :
    chilodOf d a = steerChi1 d.pd d.j -
      ((1 + dC1 d.cS d.pd d.j) * wTOf d a + d1Of d) * (Readout.stageSetup d.pd d.j).inp.steerLen :=
          by
  unfold chilodOf chiTloOf; ring

/-- In standing, the lower covector windows are positive, above the recovered lower edges of the
steer boxes, and at least `chi1` minus a small multiple of `εs`. -/
private theorem chi_lower_endpoints (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d)
    {a : ℝ} (hwT0 : 0 ≤ wTOf d a) (hwT : wTOf d a ≤ d.L.wTLin d.W d.P * d.epsS) :
    d.cS.chiRatLoR * steerChi1 d.pd d.j ≤ chilodOf d a ∧
    d.cS.chiSharpLoR * steerChi1 d.pd d.j ≤ chilodOf d a ∧
    steerChi1 d.pd d.j - (3 / 2) * ((2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) * d.epsS) ≤ chilodOf d a
        ∧
    steerChi1 d.pd d.j - (2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) * d.epsS ≤ chiTloOf d a := by
  obtain ⟨hχ0, hχlo, hχhi⟩ := steerChi1_window_of_standing d hst hP
  obtain ⟨-, -, -, -, hsC1, _, _, -⟩ := smalls d hst
  have hχ98 : steerChi1 d.pd d.j ≤ 9 / 8 := by linarith only [hχhi, hsC1]
  have hχ78 : 7 / 8 ≤ steerChi1 d.pd d.j := by linarith only [hχlo, hsC1]
  obtain ⟨hd10, -, hd1⟩ := d1_bounds d hst hχ0 hχ98
  obtain ⟨hc10, -, hc11⟩ := dC1_bounds d hst
  obtain ⟨hsL0, hsL⟩ := SteerCoreBudgets.steerLen_bounds d hst
  have hε := hst.hεs.le
  have hε2 : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hX0 : 0 ≤ (1 + dC1 d.cS d.pd d.j) * wTOf d a + d1Of d := by positivity
  have hXle : (1 + dC1 d.cS d.pd d.j) * wTOf d a + d1Of d ≤ (2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) *
      d.epsS := by nlinarith
  have hY0 : 0 ≤ (2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) * d.epsS := le_trans hX0 hXle
  have hTlo : chiTloOf d a = steerChi1 d.pd d.j - ((1 + dC1 d.cS d.pd d.j) * wTOf d a + d1Of d) :=
      by
    unfold chiTloOf; ring
  have hlod := chilod_eq d a
  have hlod_ge : steerChi1 d.pd d.j - (3 / 2) * ((2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) * d.epsS) ≤
      chilodOf d a := by
    rw [hlod]
    have h1 : ((1 + dC1 d.cS d.pd d.j) * wTOf d a + d1Of d) * (Readout.stageSetup d.pd
        d.j).inp.steerLen ≤
        ((2 * d.L.wTLin d.W d.P + 4 * d.L.kE23) * d.epsS) * (3 / 2) :=
      mul_le_mul hXle (by linarith only [hsL, hε2]) hsL0 hY0
    linarith only [h1]
  have hL := hst.hL
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith only [hst.hW.CS_gt]
  have hpos1 : 0 ≤ d.L.aPrevLin d.W := by
    unfold StageLetters.aPrevLin; have := hL.kEpsA_pos.le; have := hL.kARate_pos.le; positivity
  have hpos2 : 0 ≤ d.L.dKapLin d.W := by
    unfold StageLetters.dKapLin; have := hL.kRhoIncr_pos.le; have := hL.kRhoRate_pos.le; positivity
  have hpos3 : 0 ≤ StageLetters.d2Lin d.W d.P := by
    unfold StageLetters.d2Lin; have := hst.hP.cLam_pos.le; have := hst.hP.one_le_H2; positivity
  have hpos4 : 0 ≤ d.L.wTLin d.W d.P := by
    unfold StageLetters.wTLin; have := hL.kBlendPrev_pos.le; have := hL.kE4_pos.le; positivity
  have hkChi : 12 * d.L.wTLin d.W d.P + 24 * d.L.kE23 ≤ d.L.kChi := by
    have hdom := hst.hDom.kChi_dom2
    linarith only [hdom, hpos1, hpos2, hpos3, hpos4, hL.kE4_pos.le, hL.kChi1_pos.le,
        hL.kBlendPrev_pos.le,
      hL.kE23_pos.le, hst.hP.cLam_pos.le, sq_nonneg d.W.Cvth]
  have h1 : (12 * d.L.wTLin d.W d.P + 24 * d.L.kE23) * d.epsS ≤ d.L.kChi * d.epsS :=
    mul_le_mul_of_nonneg_right hkChi hε
  have h2 : d.L.kChi * d.epsS * (7 / 8) ≤ d.L.kChi * d.epsS * steerChi1 d.pd d.j :=
    mul_le_mul_of_nonneg_left hχ78 (mul_nonneg hL.kChi_pos.le hε)
  have hmain : (1 - d.L.kChi * d.epsS) * steerChi1 d.pd d.j ≤ chilodOf d a := by linarith
  refine ⟨by rw [chiRatLoR_val d hst]; exact hmain, by rw [chiSharpLoR_val d hst]; exact hmain, ?_,
      ?_⟩
  · linarith only [hlod_ge]
  · rw [hTlo]; linarith only [hXle]

/-- Arithmetic step for the upper covector window: under the domination `hdom`, the window end is at
most `(3/2 + k) χ`. -/
private theorem chi_upper_core {χ T P d2 c1 B E k u X : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 8) (hχlo : 1 - u ≤ χ)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 4) (hT : χ - X ≤ T)
    (hP1 : 1 ≤ P) (hP : P ≤ 3 / 2) (hc10 : 0 ≤ c1) (hc1 : c1 ≤ 1 / 2)
    (hd20 : 0 ≤ d2) (hB0 : 0 ≤ B) (hE0 : 0 ≤ E) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 4)
    (hdom : c1 / 2 + 3 / 4 * (P - 1) + 3 * u + 9 / 4 * X + 3 / 4 * d2 + B + E ≤ k) :
    χ + B * 1 + (1 + c1) * (P / T + d2) * 1 ^ 2 / 2 + E ≤ (3 / 2 + k) * χ := by
  set t := u + X with ht
  have hTlo : 1 - t ≤ T := by rw [ht]; linarith
  have h1t : 0 < 1 - t := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le h1t hTlo
  have hinv : 1 / T ≤ 1 + 2 * t := by
    rw [div_le_iff₀ hTpos]
    have : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
    nlinarith
  have hinv0 : 0 ≤ 1 / T := by positivity
  have hnum : (1 + c1) * P ≤ 1 + c1 + 3 / 2 * (P - 1) := by nlinarith
  have hA : (1 + c1) * (P / T) ≤ (1 + c1 + 3 / 2 * (P - 1)) * (1 + 2 * t) := by
    have : (1 + c1) * (P / T) = ((1 + c1) * P) * (1 / T) := by ring
    rw [this]
    exact mul_le_mul hnum hinv hinv0 (by linarith)
  have hA' : (1 + c1 + 3 / 2 * (P - 1)) * (1 + 2 * t) ≤ 1 + c1 + 3 / 2 * (P - 1) + 9 / 2 * t := by
    nlinarith
  have hd2' : (1 + c1) * d2 ≤ 3 / 2 * d2 := by nlinarith
  have hmid : (1 + c1) * (P / T + d2) * 1 ^ 2 / 2 ≤
      1 / 2 + c1 / 2 + 3 / 4 * (P - 1) + 9 / 4 * t + 3 / 4 * d2 := by linarith
  have hR : (1 - u) / 2 + k * (1 - u) ≤ (3 / 2 + k) * χ - χ := by nlinarith
  have hku : k * (1 - u) ≥ k - u / 4 := by nlinarith
  rw [mul_one]
  rw [ht] at hmid
  linarith

/-- In standing, the upper covector window over the steer lies below the recovered upper edges
`chiRatHiR chi1` and `chiSharpHiR chi1`. -/
private theorem chi_upper_endpoints (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    chiThiOf d (a1Of d) + ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) *
        ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiRatHiR * steerChi1 d.pd d.j ∧
    chiThiOf d (a1Of d) + ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) *
        ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ d.cS.chiSharpHiR * steerChi1 d.pd d.j :=
            by
  obtain ⟨hχ0, hχlo, hχhi⟩ := steerChi1_window_of_standing d hst hP
  obtain ⟨hsA, hsK, _, hsE4, hsC1, hsW, hsE, _⟩ := smalls d hst
  obtain ⟨ha0, haA, _⟩ := aPrevTolA_bounds d hst
  obtain ⟨hk0, hkA, _⟩ := dKap_bounds d hst
  obtain ⟨hd20, _, hd2, -⟩ := d2_bounds d hst hP
  obtain ⟨hc10, hc1A, hc11⟩ := dC1_bounds d hst
  have ha10 := a1Of_nonneg d hst
  have ha1 := a1_le_kE4 d hst
  obtain ⟨hwT0, hwT, hTlo45, hlod34, hWhid⟩ :=
    RecoverSChiWLettersW.core d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20 hd2
  have hχ98 : steerChi1 d.pd d.j ≤ 9 / 8 := by linarith only [hχhi, hsC1]
  obtain ⟨hd10, -, hd1⟩ := d1_bounds d hst hχ0 hχ98
  obtain ⟨_, hΛ, hlam0, hκ₀, -, -, hsL1⟩ := clocks_of_standing d hst
  have hε := hst.hεs.le
  have hε2 : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hL := hst.hL
  have hCT : 0 ≤ d.W.CT := by unfold LemmaSWindows.CT; linarith only [hst.hW.CS_gt]
  have hsε : tiltScaleAt d.pd d.j ≤ d.epsS := SteerCoreBudgets.tiltScale_le_eps d hst
  have hs3 : (d.L.aPrevLin d.W + d.L.dKapLin d.W + d.L.kE4) * d.epsS ≤ 1 / 8 := by
    have h := hst.hsmall.chiW_small
    have hpos3 : 0 ≤ StageLetters.d2Lin d.W d.P := by
      unfold StageLetters.d2Lin; have := hst.hP.cLam_pos.le; have := hst.hP.one_le_H2; positivity
    have hpos4 : 0 ≤ d.L.wTLin d.W d.P := by
      unfold StageLetters.wTLin; have := hL.kBlendPrev_pos.le; have := hL.kE4_pos.le
      have : 0 ≤ d.L.dKapLin d.W := by
        unfold StageLetters.dKapLin; have := hL.kRhoIncr_pos.le; have :=
            hL.kRhoRate_pos.le; positivity
      positivity
    nlinarith only [h, mul_nonneg hpos3 hε, mul_nonneg hpos4 hε, mul_nonneg hL.kChi1_pos.le hε,
      mul_nonneg hL.kE23_pos.le hε, mul_nonneg (sq_nonneg d.W.Cvth) hε, mul_nonneg hL.kEpsA_pos.le
          hε,
      mul_nonneg (mul_nonneg hL.kARate_pos.le hCT) hε]
  have hc20 : 0 ≤ dC2 d.cS := by unfold dC2; positivity
  have hc2 : dC2 d.cS ≤ d.L.aPrevLin d.W * d.epsS + (9 / 8) * (d.L.dKapLin d.W * d.epsS) := by
    unfold dC2; nlinarith only [haA, hkA, hk0, ha0, hsA]
  have hd30 : 0 ≤ d3Of d (a1Of d) := by unfold d3Of dC3; positivity
  have hd3 : d3Of d (a1Of d) ≤ d.L.kE4 * d.epsS + (9 / 8) * (d.L.dKapLin d.W * d.epsS) := by
    unfold d3Of dC3; nlinarith only [ha1, hkA, hk0, ha10, hsE4]
  have hc2small : dC2 d.cS ≤ 1 / 4 := by linarith
  have hP1 : 1 ≤ (1 + dC2 d.cS) * (1 + d3Of d (a1Of d)) := by nlinarith only [hc20, hd30]
  have hPm1 : (1 + dC2 d.cS) * (1 + d3Of d (a1Of d)) - 1 ≤ dC2 d.cS + (5 / 4) * d3Of d (a1Of d) :=
      by
    nlinarith only [hc20, hd30, hc2small]
  have hP : (1 + dC2 d.cS) * (1 + d3Of d (a1Of d)) ≤ 3 / 2 := by linarith
  have hX0 : 0 ≤ (1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) + d1Of d := by positivity
  have hXle : (1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) + d1Of d ≤
      (3 / 2) * (d.L.wTLin d.W d.P * d.epsS) + 4 * d.L.kE23 * d.epsS := by
    have h1 : (1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) ≤ (3 / 2) * (d.L.wTLin d.W d.P * d.epsS) :=
      mul_le_mul (by linarith only [hc11]) hwT hwT0 (by norm_num)
    linarith only [h1, hd1]
  have hX : (1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) + d1Of d ≤ 1 / 4 := by linarith
  have hT : steerChi1 d.pd d.j - ((1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) + d1Of d) ≤ chiTloOf d
      (a1Of d) := by
    unfold chiTloOf; linarith only []
  have hw0 := omPrevR_blend_val d hst
  have hB0 : 0 ≤ (1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d := by
    rw [hw0]; have := hL.kBlendPrev_pos.le; positivity
  have hBle : (1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d ≤
      (3 / 2) * (d.L.kBlendPrev * d.epsS) + 4 * d.L.kE23 * d.epsS := by
    rw [hw0]
    have h1 : (1 + dC1 d.cS d.pd d.j) * (d.L.kBlendPrev * d.epsS) ≤ (3 / 2) * (d.L.kBlendPrev *
        d.epsS) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc11]) (mul_nonneg hL.kBlendPrev_pos.le hε)
    linarith only [h1, hd1]
  have hL1 : (Readout.stageSetup d.pd d.j).inp.steerLen - 1 = 1 / (Readout.stageSetup d.pd
      d.j).inp.Lam := by
    rw [ChiWInputs.steerLen_eq d]; ring
  have hL10 : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen - 1 := by rw [hL1]; positivity
  have hL1ε : (Readout.stageSetup d.pd d.j).inp.steerLen - 1 ≤ d.epsS := by
    rw [hL1]; exact ChiWInputs.inv_Lam_le_eps d hst
  have hΩ : d.L.kOmegaPrev * d.epsS ≤ 1 / 4 := by
    have h1 := hst.hsmall.omPrev_eps
    have h2 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith only [h1, h2]
  have hWh0 : 0 ≤ WhidOf d (a1Of d) := by
    have hWT0 : 0 ≤ WTOf d (a1Of d) := by
      unfold WTOf; rw [hw0]; have := hL.kBlendPrev_pos.le; positivity
    unfold WhidOf dC3; positivity
  have hE0 : 0 ≤ ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) := by positivity
  have hcL := hst.hP.cLam_pos.le
  have hEle : ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ ((15 / 8) + (3 / 2) * d.P.cLam) * d.epsS +
          2 * (d.L.kE23 * d.epsS) := by
    have hWh : WhidOf d (a1Of d) ≤ 5 / 4 + d.P.cLam := by linarith only [hWhid, hΩ]
    have h1 : (1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) ≤ (3 / 2) * (5 / 4 + d.P.cLam) :=
      mul_le_mul (by linarith only [hc11]) hWh hWh0 (by norm_num)
    have h2 : (1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d ≤ (3 / 2) * (5 / 4 + d.P.cLam) +
        4 * d.L.kE23 * d.epsS := by linarith
    have hN : 0 ≤ (3 / 2) * (5 / 4 + d.P.cLam) + 4 * d.L.kE23 * d.epsS := by linarith
    have h3 := mul_le_mul h2 hL1ε hL10 hN
    have h4 : 4 * d.L.kE23 * d.epsS * d.epsS ≤ 2 * (d.L.kE23 * d.epsS) := by
      nlinarith only [hε2, mul_nonneg hL.kE23_pos.le hε, hε]
    nlinarith only [h3, h4, hcL, hε]
  have hk : d.L.kChi * d.epsS ≤ 1 / 4 := hst.hsmall.quarter_chi
  have hk0' : 0 ≤ d.L.kChi * d.epsS := mul_nonneg hL.kChi_pos.le hε
  have hu0 : 0 ≤ d.L.kChi1 * d.epsS := mul_nonneg hL.kChi1_pos.le hε
  have hc1lin : dC1 d.cS d.pd d.j ≤ d.L.dKapLin d.W * d.epsS + (81 / 32) * (d.W.Cvth ^ 2 * d.epsS)
      := by
    have h1 : (81 / 16) * (d.W.Cvth ^ 2 * d.epsS) * tiltScaleAt d.pd d.j ≤ (81 / 16) * (d.W.Cvth ^ 2
        * d.epsS) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hsε.trans hε2) (by positivity)
    linarith only [hc1A, h1]
  have hdomL := hst.hDom.kChi_dom2
  have hdomε := mul_le_mul_of_nonneg_right hdomL hε
  have hdom : dC1 d.cS d.pd d.j / 2 + 3 / 4 * ((1 + dC2 d.cS) * (1 + d3Of d (a1Of d)) - 1) +
      3 * (d.L.kChi1 * d.epsS) + 9 / 4 * ((1 + dC1 d.cS d.pd d.j) * wTOf d (a1Of d) + d1Of d) +
      3 / 4 * d2Of d (ZhiOf d) + ((1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d) +
      ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) * ((Readout.stageSetup d.pd
          d.j).inp.steerLen - 1) ≤
      d.L.kChi * d.epsS := by grind
  have hmain := chi_upper_core (B := (1 + dC1 d.cS d.pd d.j) * d.cB.omPrevR + d1Of d)
    (E := ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) * ((Readout.stageSetup d.pd
        d.j).inp.steerLen - 1))
    hu0 hsC1 hχlo hX0 hX hT hP1 hP hc10 hc11 hd20 hB0 hE0 hk0' hk hdom
  have hgoal : chiThiOf d (a1Of d) + ((1 + dC1 d.cS d.pd d.j) * WhidOf d (a1Of d) + d1Of d) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) ≤ (3 / 2 + d.L.kChi * d.epsS) * steerChi1
          d.pd d.j := by
    unfold chiThiOf; exact hmain
  exact ⟨by rw [chiRatHiR_val d hst]; exact hgoal, by rw [chiSharpHiR_val d hst]; exact hgoal⟩

/-- In standing, along a run without kick, the letter formulas satisfy `ChiWLetterFacts` with
deviation `a1Of`. -/
theorem chiWLetterFacts_of_standing (d : LeafData) (hst : GenStanding d)
    (hP : GenPreSteerPath d) :
    ChiWLetterFacts d (a1Of d) := by
  obtain ⟨hχ0, hχlo, hχhi⟩ := steerChi1_window_of_standing d hst hP
  obtain ⟨ha0, haA, haA1⟩ := aPrevTolA_bounds d hst
  obtain ⟨hd20, -, hd2, hrel⟩ := d2_bounds d hst hP
  have ha10 := a1Of_nonneg d hst
  have ha1 := a1_le_kE4 d hst
  obtain ⟨hwT0, hwT, -, -, -⟩ := RecoverSChiWLettersW.core d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20
      hd2
  obtain ⟨hlo7, hlo9, -, -⟩ := chi_lower_endpoints d hst hP hwT0 hwT
  obtain ⟨hhi7, hhi9⟩ := chi_upper_endpoints d hst hP
  exact
    { a1_nonneg := ha10
      z1_dev := z1_dev_of_standing d hst hP
      aPrevTolA_nonneg := ha0
      aPrevTolA_le := haA1
      rel := hrel
      chiTlo_pos := RecoverSChiWLettersW.chiTlo_pos_of d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20 hd2
      chilod_pos := RecoverSChiWLettersW.chilod_pos_of d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20 hd2
      wLoR_le := RecoverSChiWLettersW.wLoR_le_of d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20 hd2
      wSharpLoR_le := RecoverSChiWLettersW.wSharpLoR_le_of d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20
          hd2
      Whid_le_wHiR := RecoverSChiWLettersW.Whid_le_wHiR_of d hst hχ0 hχlo hχhi ha10 ha1 ha0 haA hd20
          hd2
      chiRatLoR_le := hlo7
      chiSharpLoR_le := hlo9
      chiThi_le_chiRatHiR := hhi7
      chiThi_le_chiSharpHiR := hhi9 }

end RecoverSChiWLetters
end StageAux
end Skeleton
end AffineCore
