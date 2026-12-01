/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
public import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.BlendTilts

/-!
# The floor `GloB` of the blend coefficient

In standing at a later stage, the floor `GloB` on the coefficient `acoef` of the newest layer during
the blend is at least `sigma (j - 1)^2 tiltScale / 7` (`GloB_ge7`). `GloB_eq` unfolds the floor,
`GloB_records` reads off the box constants of the leaf datum that enter it, and the rest is
arithmetic: a lower bound on the numerator, `sin y ≥ 15y/16` for small `y`, and a ratio of drift
factors at least `1/2`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RateSharpSched

open Protocol BoxesGeneric Leaves InitBSFactsBOfStanding

/-- The arithmetic of the older mass coefficient: `(1 + a) ε / ((1 - ε^2) L) ≤ 3 ε^2` when
`28 ε ≤ 1`, `ε L ≥ 1` and `1 + a ≤ 3/2`. -/
private theorem oldMass_coef_le {ε L a : ℝ} (hε : 0 < ε) (h28 : 28 * ε ≤ 1) (hL : 0 < L)
    (hL1 : 1 ≤ ε * L) (ha : 1 + a ≤ 3 / 2) :
    (1 + a) * (ε / ((1 - ε ^ 2) * L)) ≤ 3 * ε ^ 2 := by
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hden : 0 < (1 - ε ^ 2) * L := mul_pos h1ε hL
  have hfrac : ε / ((1 - ε ^ 2) * L) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ hden]
    have h2 : 0 ≤ 2 * ε * (1 - ε ^ 2) := by nlinarith
    calc ε ≤ 2 * ε * (1 - ε ^ 2) * 1 := by nlinarith
      _ ≤ 2 * ε * (1 - ε ^ 2) * (ε * L) := mul_le_mul_of_nonneg_left hL1 h2
      _ = 2 * ε ^ 2 * ((1 - ε ^ 2) * L) := by ring
  have hfrac0 : 0 ≤ ε / ((1 - ε ^ 2) * L) := div_nonneg hε.le hden.le
  calc (1 + a) * (ε / ((1 - ε ^ 2) * L)) ≤ (3 / 2) * (2 * ε ^ 2) :=
        mul_le_mul ha hfrac hfrac0 (by norm_num)
    _ = 3 * ε ^ 2 := by ring

/-- `15/16 · y ≤ sin y` for `0 < y ≤ 1/2`. -/
private theorem sin_ge_of_small {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) :
    15 / 16 * y ≤ Real.sin y := by
  have h := Real.sin_gt_sub_cube h0
  nlinarith [h, h0, h1, sq_nonneg y, mul_pos h0 h0]

/-- The numerator of the floor is at least `31/100 σ^2 s` once the amplitude tolerance, the tilt,
the base amplitude and the older mass are within their bounds. -/
private theorem numerator_ge {σ s ε aP v A0 M S : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h28 : 28 * ε ≤ 1) (haP : aP ≤ 1 / 2) (hv : 3 / 4 ≤ v) (hS : 15 / 16 * (v * s) ≤ S)
    (hA0 : A0 ≤ ε * (σ ^ 2 * s)) (hM : M ≤ 3 * ε ^ 2 * (σ ^ 2 * s)) :
    31 / 100 * (σ ^ 2 * s) ≤ (1 - aP) * σ ^ 2 * S - A0 - M := by
  have hX : 0 ≤ σ ^ 2 * s := by positivity
  have hS0 : 15 / 16 * (3 / 4 * s) ≤ S := le_trans (by nlinarith [hs.le]) hS
  have hSnn : 0 ≤ S := le_trans (by positivity) hS0
  have hpar : (1 / 2) * σ ^ 2 * (15 / 16 * (3 / 4 * s)) ≤ (1 - aP) * σ ^ 2 * S :=
    calc (1 / 2) * σ ^ 2 * (15 / 16 * (3 / 4 * s)) ≤ (1 / 2) * σ ^ 2 * S :=
          mul_le_mul_of_nonneg_left hS0 (by positivity)
      _ ≤ (1 - aP) * σ ^ 2 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg σ)) hSnn
  have hεA : ε * (σ ^ 2 * s) ≤ (1 / 28) * (σ ^ 2 * s) := mul_le_mul_of_nonneg_right (by linarith) hX
  have hεM : 3 * ε ^ 2 * (σ ^ 2 * s) ≤ (3 / 784) * (σ ^ 2 * s) := by nlinarith
  nlinarith [hpar, hεA, hεM, hX]

/-- In standing, the box constants that enter the floor: the amplitude tolerances, the tilt and
covector drifts and the recovered edges of the growth boxes, as functions of `ε`, `εs` and the
letters. -/
private theorem GloB_records (d : LeafData) (hst : GenStanding d) :
    d.cB.carried.aPrevTolA = 2 * BoxesGeneric.blendAPrevTol d.W d.L d.epsS ∧
    d.cB.carried.aOldTolA = 2 * d.eps ∧
    d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) ∧
    d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS ∧
    d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS ∧
    d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [hst.hcBeq]; rfl)
    | (rw [hst.hcGeq]; rfl)

/-- The floor `GloB` written out: the amplitude, tilt and base terms minus the older mass, times the
ratio of the covector length edges and drift factors. -/
private theorem GloB_eq (d : LeafData) (hN : (setupAt d.pd d.j).inp.Nlay ≠ 0) :
    BlendAcoefRate.GloB d.cG d.cB d.pd d.j =
      ((1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
            Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * tiltScaleAt d.pd d.j) -
          |(setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j) *
        (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) /
          (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA)) := by
  unfold BlendAcoefRate.GloB RecoverBPampBoxes.acoefLoBlend
  field_simp

/-- `(1 - g) e^{-2b} / ((1 + 2g) e^{2b}) ≥ 1/2` when `g, b ≥ 0` and `g + 2b ≤ 1/4`. -/
private theorem ratio_ge_half {g b : ℝ} (hg0 : 0 ≤ g) (hb0 : 0 ≤ b) (hgb : g + 2 * b ≤ 1 / 4) :
    1 / 2 ≤ (1 - g) * Real.exp (-(2 * b)) / ((1 + 2 * g) * Real.exp (2 * b)) := by
  have hden : 0 < (1 + 2 * g) * Real.exp (2 * b) := by positivity
  rw [le_div_iff₀ hden]
  have he2 : Real.exp (2 * b) * Real.exp (-(2 * b)) = 1 := by cas
  have hepos : 0 < Real.exp (2 * b) := Real.exp_pos _
  have heneg : 0 < Real.exp (-(2 * b)) := Real.exp_pos _
  have h4 : 1 - 4 * b ≤ Real.exp (-(2 * b)) * Real.exp (-(2 * b)) := by
    have h1 := Real.one_sub_le_exp_neg (2 * b)
    have : (1 - 2 * b) * (1 - 2 * b) ≤ Real.exp (-(2 * b)) * Real.exp (-(2 * b)) :=
      mul_le_mul h1 h1 (by linarith) heneg.le
    nlinarith
  have key : (1 + 2 * g) ≤ 2 * (1 - g) * (1 - 4 * b) := by nlinarith
  have hE : 0 ≤ Real.exp (2 * b) * Real.exp (2 * b) := by positivity
  have h5 : (1 - 4 * b) * (Real.exp (2 * b) * Real.exp (2 * b)) ≤ 1 := by nlinarith
  have hg1 : 0 ≤ 1 - g := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hE, h5, hepos, heneg, he2,
    mul_nonneg hg1 hepos.le]

/-- In standing, the blend floor is at least `sigma (j - 1)^2 tiltScale / 7`. -/
theorem GloB_ge7 (d : LeafData) (hst : GenStanding d) :
    sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j / 7 ≤
      BlendAcoefRate.GloB d.cG d.cB d.pd d.j := by
  have hj := hst.one_le
  have hpre : GrowthPlanting.PreStanding d := GrowthPlanting.PreStanding.of hst
  have hεs := hst.hεs
  obtain ⟨haP, haO, hvD, hρA, hvLo, hχLo, hχHi⟩ := GloB_records d hst
  have hε4 : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε0 : 0 < d.eps := hst.hε
  have h28 : 28 * d.epsS ≤ 1 := hst.hsmall.eps_28th
  have hKF : 0 < d.L.kF := hst.hL.kF_pos
  have hbID0 : 0 ≤ d.L.blendInnerDrift d.W :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hst.hL
  have htf := hst.hsmall.tiltfloor_small
  have hGD0 : 0 ≤ d.L.kGrowthDrift * d.epsS := mul_nonneg hst.hL.kGrowthDrift_pos.le hεs.le
  have hb0 : 0 ≤ d.L.blendInnerDrift d.W * d.epsS := mul_nonneg hbID0 hεs.le
  have hGD4 : d.L.kGrowthDrift * d.epsS + 2 * (d.L.blendInnerDrift d.W * d.epsS) ≤ 1 / 4 := by
    nlinarith
  have haP2 : d.cB.carried.aPrevTolA ≤ 1 / 2 := by
    rw [haP]
    unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have hd := hst.hDom.kEpsA_dom2
    have hq := hst.hsmall.epsA_quarter
    have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
    have := mul_nonneg (mul_nonneg hst.hL.kARate_pos.le hCT) hεs.le
    nlinarith [mul_le_mul_of_nonneg_right hd hεs.le]
  have haO2 : 0 ≤ 1 + d.cB.carried.aOldTolA ∧ 1 + d.cB.carried.aOldTolA ≤ 3 / 2 := by grind
  have hσeq : sigAt d.pd (d.j - 1) = d.S.sigma d.j := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
        1 = d.j by omega]
  have hseq : tiltScaleAt d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    GrowthFactsBRatesOfLetters.tiltScaleAt_eq d d.j
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < d.S.sTilt d.P d.N1 d.k (d.j + 1) := hst.sched.sTilt_pos
  obtain ⟨hsε, hL1⟩ := GrowthPlanting.sTilt_le_epsS hpre
  have hs1 : d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ 1 / 28 := by linarith
  have hσs : 0 < d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1) := by positivity
  have hA0eq : (setupAt d.pd d.j).P.A0 = d.P.A0 :=
    ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  have hA0 : |(setupAt d.pd d.j).P.A0| ≤
      d.epsS * (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
    rw [hA0eq, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
    exact GrowthPlanting.A0_le_sigma_sq_tilt hpre
  have hM : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤
      3 * d.epsS ^ 2 * (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
    have h : RecoverBPampBoxes.oldMassB d.cB d.pd d.j ≤ _ := oldMassBlend_le hpre haO2.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (oldMass_coef_le hεs h28 hpre.sched.logGain_pos hL1 haO2.2) hσs.le)
  have hv34 : 3 / 4 ≤ d.cG.box.vthTopLoR - d.cB.vthTopDriftA := by rw [hvLo, hvD]; linarith
  have hv1 : d.cG.box.vthTopLoR - d.cB.vthTopDriftA ≤ 1 := by rw [hvLo, hvD]; linarith
  have hvs0 : 0 < (d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    mul_pos (by linarith) hs0
  have hvs1 : (d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤
      1 / 2 := by
    have := mul_le_mul hv1 hs1 hs0.le (by linarith)
    linarith
  have hsin := sin_ge_of_small hvs0 hvs1
  have hnum := numerator_ge (σ := d.S.sigma d.j) hs0 hεs h28 haP2 hv34 hsin hA0 hM
  have hratio : 1 / 2 ≤ d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) /
      (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA) := by
    rw [hχLo, hχHi, hρA]
    exact ratio_ge_half hGD0 hb0 hGD4
  have hN : (setupAt d.pd d.j).inp.Nlay ≠ 0 := by
    have : (setupAt d.pd d.j).inp.Nlay = N d.P d.N1 (d.j + 1) := by rfl
    rw [this]
    exact (lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_pre hpre (d.j + 1) (by omega))).ne'
  rw [GloB_eq d hN, hσeq, hseq]
  have hnum0 : 0 ≤ (1 - d.cB.carried.aPrevTolA) * d.S.sigma d.j ^ 2 *
          Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * d.S.sTilt d.P d.N1 d.k (d.j + 1)) -
        |(setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j :=
    le_trans (by positivity) hnum
  calc d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1) / 7
      ≤ 31 / 100 * (d.S.sigma d.j ^ 2 * d.S.sTilt d.P d.N1 d.k (d.j + 1)) * (1 / 2) := by linarith
    _ ≤ _ := mul_le_mul hnum hratio (by norm_num) hnum0

end AffineCore.Skeleton.StageAux.RateSharpSched
