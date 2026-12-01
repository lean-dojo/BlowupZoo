/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.ConstsOfLetters
public import AffineCore.Skeleton.Framework.StageAux.OldStrainSteer

/-!
# Budgets of the older layers during the steer

During the steer of stage `j`, the rates at which the ratio `rho` and the amplitude of the previous
layer drift, multiplied by the steer duration `steerLen / Γ`, stay within the core budgets
`K.rhoRateS εs` and `K.aRateS εs` of the core constants (`coreBudget_rho`, `coreBudget_A`). The
proofs compare the scales `σ_(j-2) s_(j-1)` and `σ_(j-1) s_j` of consecutive stages.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux

open BoxesGeneric OldStrainSteer Protocol Protocol.StageSetup StageAnalysis

/-- `((1 + e) / (1 - e))² ≤ 25/9` for `0 < e ≤ 1/4`. -/
private theorem coreBudget_ratio_sq_le {e : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 4) :
    ((1 + e) / (1 - e)) ^ 2 ≤ 25 / 9 := by cas

/-- `SL / G ≤ (1 + e) / ((1 - e) X)` when `SL ≤ 1 + e` and `(1 - e) X ≤ G`. -/
theorem coreBudget_duration_le {e SL G X : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 4) (hX : 0 < X)
    (hSL : SL ≤ 1 + e) (hSL0 : 0 ≤ SL) (hG : (1 - e) * X ≤ G) :
    SL / G ≤ (1 + e) / ((1 - e) * X) := by
  have h1 : 0 < 1 - e := by linarith
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  rw [div_le_div_iff₀ hG0 (by positivity)]
  nlinarith

/-- The drift rate of `rho` for the previous layer times the steer duration is at most
`K.rhoRateS εs`, given the rate bound, the scale comparison `σ_(j-2) s_(j-1) ≤ εs σ_(j-1) s_j` and
the lower bound on `Γ`. -/
theorem coreBudget_rho {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs : ℝ}
    {pd : ProtocolData} {j : ℕ} {cS : SteerBoxConsts} {K : CoreConsts}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs) (hεs4 : εs ≤ 1 / 4)
    (hK : K = CoreConsts.ofLetters W L)
    (h_rho : rhoRatePrev cS pd j ≤
      4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (sigAt pd (j - 2) * tiltScaleAt pd (j - 1)))
    (h13 : sigAt pd (j - 2) * tiltScaleAt pd (j - 1) ≤ εs * (sigAt pd (j - 1) * tiltScaleAt pd j))
    (hGam : (1 - εs) * (sigAt pd (j - 1) * tiltScaleAt pd j) ≤ (Readout.stageSetup pd j).inp.Gam)
    (hσ : 0 < sigAt pd (j - 1)) (hs : 0 < tiltScaleAt pd j)
    (hsteer : (Readout.stageSetup pd j).inp.steerLen ≤ 1 + εs)
    (hsteer0 : 0 ≤ (Readout.stageSetup pd j).inp.steerLen) :
    rhoRatePrev cS pd j *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam) ≤
      K.rhoRateS * εs := by
  subst hK
  change _ ≤ L.kRhoRate * W.CT * εs
  set X : ℝ := sigAt pd (j - 1) * tiltScaleAt pd j
  have hX0 : 0 < X := mul_pos hσ hs
  have h1e : 0 < 1 - εs := by linarith
  have hG0 : 0 < (Readout.stageSetup pd j).inp.Gam := lt_of_lt_of_le (by positivity) hGam
  have hCW : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 0 < W.Cvth := by linarith [hW.Cvth_gt]
  have hdur := coreBudget_duration_le hεs hεs4 hX0 hsteer hsteer0 hGam
  have hdur0 : 0 ≤ (Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam :=
    div_nonneg hsteer0 hG0.le
  have hR : rhoRatePrev cS pd j ≤ 4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (εs * X) :=
    h_rho.trans (mul_le_mul_of_nonneg_left h13 (by positivity))
  have hRb0 : 0 ≤ 4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (εs * X) := by positivity
  have step1 : rhoRatePrev cS pd j *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam) ≤
      (4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (εs * X)) * ((1 + εs) / ((1 - εs) * X)) :=
    (mul_le_mul_of_nonneg_right hR hdur0).trans (mul_le_mul_of_nonneg_left hdur hRb0)
  have step2 :
      (4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (εs * X)) * ((1 + εs) / ((1 - εs) * X)) =
      4 * W.CW * W.Cvth * εs * ((1 + εs) / (1 - εs)) ^ 2 := by cas
  have hsq := coreBudget_ratio_sq_le hεs hεs4
  have hdomR : 10 * W.CW * W.Cvth ≤ L.kRhoRate := hDom.kRhoRate_dom
  have hCT : 2 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hKR : 0 ≤ L.kRhoRate := hL.kRhoRate_pos.le
  calc rhoRatePrev cS pd j *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam)
      ≤ 4 * W.CW * W.Cvth * εs * ((1 + εs) / (1 - εs)) ^ 2 := by rw [← step2]; exact step1
    _ ≤ 4 * W.CW * W.Cvth * εs * (25 / 9) := by cas
    _ ≤ L.kRhoRate * W.CT * εs := by
        have h20 : 10 * W.CW * W.Cvth * 2 ≤ L.kRhoRate * W.CT :=
          mul_le_mul hdomR hCT (by norm_num) hKR
        have hCC : 0 ≤ W.CW * W.Cvth * εs := by positivity
        nlinarith

/-- The drift rates of `rho` and of the logarithm of the previous amplitude, times the steer
duration, are at most `K.aRateS εs`, under the same scale facts and the bound on the logarithmic
rate. -/
theorem coreBudget_A {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs : ℝ}
    {pd : ProtocolData} {j : ℕ} {cS : SteerBoxConsts} {K : CoreConsts} {A0 : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hPW : P.Compatible W)
    (hP : P.Admissible) (hεs4 : εs ≤ 1 / 4)
    (hK : K = CoreConsts.ofLetters W L)
    (h_rho : rhoRatePrev cS pd j ≤
      4 * W.CW * W.Cvth * ((1 + εs) / (1 - εs)) * (sigAt pd (j - 2) * tiltScaleAt pd (j - 1)))
    (h_A : logPRatePrev cS pd j A0 ≤
      6 * W.CWall / (1 - cS.carried.aPrevTolA) * (sigAt pd (j - 2) ^ 2 / sigAt pd (j - 1)))
    (ha : cS.carried.aPrevTolA ≤ 1 / 2)
    (h13 : sigAt pd (j - 2) * tiltScaleAt pd (j - 1) ≤ εs * (sigAt pd (j - 1) * tiltScaleAt pd j))
    (hsm : sigAt pd (j - 2) * (Readout.stageSetup pd j).inp.Lam ≤
      tiltScaleAt pd j * sigAt pd (j - 1))
    (hLam : 1 ≤ εs * (Readout.stageSetup pd j).inp.Lam) (hs_le : tiltScaleAt pd j ≤ εs)
    (hGam : (1 - εs) * (sigAt pd (j - 1) * tiltScaleAt pd j) ≤ (Readout.stageSetup pd j).inp.Gam)
    (hσ : 0 < sigAt pd (j - 1)) (hσ2 : 0 ≤ sigAt pd (j - 2)) (hs : 0 < tiltScaleAt pd j)
    (hsteer : (Readout.stageSetup pd j).inp.steerLen ≤ 1 + εs)
    (hsteer0 : 0 ≤ (Readout.stageSetup pd j).inp.steerLen) :
    (rhoRatePrev cS pd j + logPRatePrev cS pd j A0) *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam) ≤
      K.aRateS * εs := by
  have hεs : 0 < εs := by linarith
  have hrho := coreBudget_rho (cS := cS) hW hL hDom hεs hεs4 hK h_rho h13 hGam hσ hs hsteer hsteer0
  subst hK
  change _ ≤ L.kRhoRate * W.CT * εs at hrho
  change _ ≤ L.kARate * W.CT * εs
  set X : ℝ := sigAt pd (j - 1) * tiltScaleAt pd j with hX
  set Lam : ℝ := (Readout.stageSetup pd j).inp.Lam
  have hX0 : 0 < X := mul_pos hσ hs
  have h1e : 0 < 1 - εs := by linarith
  have hG0 : 0 < (Readout.stageSetup pd j).inp.Gam := lt_of_lt_of_le (by positivity) hGam
  have hCWall : 0 < W.CWall := by linarith [hPW.CWall_gt, hP.cLam_pos]
  have hLam0 : 0 < Lam := by
    rcases lt_or_ge 0 Lam with h | h
    · exact h
    · have : εs * Lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεs.le h
      linarith
  have hinvLam : 1 / Lam ≤ εs := by rw [div_le_iff₀ hLam0]; linarith
  have hdur := coreBudget_duration_le hεs hεs4 hX0 hsteer hsteer0 hGam
  have hdur0 : 0 ≤ (Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam :=
    div_nonneg hsteer0 hG0.le
  have h1a : 1 / 2 ≤ 1 - cS.carried.aPrevTolA := by linarith
  have hfrac : 6 * W.CWall / (1 - cS.carried.aPrevTolA) ≤ 12 * W.CWall := by
    rw [div_le_iff₀ (by linarith)]
    have : 12 * W.CWall * (1 / 2) ≤ 12 * W.CWall * (1 - cS.carried.aPrevTolA) :=
      mul_le_mul_of_nonneg_left h1a (by positivity)
    linarith
  have hσpp : sigAt pd (j - 2) ≤ tiltScaleAt pd j * sigAt pd (j - 1) / Lam := by
    rw [le_div_iff₀ hLam0]; exact hsm
  have hσpp2 : sigAt pd (j - 2) ^ 2 ≤ (tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 :=
    pow_le_pow_left₀ hσ2 hσpp 2
  have hLb : logPRatePrev cS pd j A0 ≤
      12 * W.CWall * ((tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1)) := by
    refine h_A.trans ?_
    have h2 : sigAt pd (j - 2) ^ 2 / sigAt pd (j - 1) ≤
        (tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1) :=
      div_le_div_of_nonneg_right hσpp2 hσ.le
    have h3 : 0 ≤ sigAt pd (j - 2) ^ 2 / sigAt pd (j - 1) := by positivity
    calc 6 * W.CWall / (1 - cS.carried.aPrevTolA) * (sigAt pd (j - 2) ^ 2 / sigAt pd (j - 1))
        ≤ 12 * W.CWall * (sigAt pd (j - 2) ^ 2 / sigAt pd (j - 1)) :=
          mul_le_mul_of_nonneg_right hfrac h3
      _ ≤ 12 * W.CWall * ((tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hLb0 :
      0 ≤ 12 * W.CWall * ((tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1)) := by
    positivity
  have stepA : logPRatePrev cS pd j A0 *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam) ≤
      12 * W.CWall * ((tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1)) *
        ((1 + εs) / ((1 - εs) * X)) :=
    (mul_le_mul_of_nonneg_right hLb hdur0).trans (mul_le_mul_of_nonneg_left hdur hLb0)
  have stepA2 :
      12 * W.CWall * ((tiltScaleAt pd j * sigAt pd (j - 1) / Lam) ^ 2 / sigAt pd (j - 1)) *
        ((1 + εs) / ((1 - εs) * X)) =
      12 * W.CWall * tiltScaleAt pd j * (1 / Lam) ^ 2 * ((1 + εs) / (1 - εs)) := by grind
  have hq : (1 + εs) / (1 - εs) ≤ 5 / 3 := by rw [div_le_iff₀ h1e]; linarith
  have hq0 : 0 ≤ (1 + εs) / (1 - εs) := by positivity
  have hinv0 : 0 ≤ 1 / Lam := by positivity
  have hA_fin : logPRatePrev cS pd j A0 *
        ((Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam) ≤
      2 * W.CWall * εs := by
    have h := stepA
    rw [stepA2] at h
    refine h.trans ?_
    have hs3 : tiltScaleAt pd j * (1 / Lam) ^ 2 ≤ εs * εs ^ 2 := by
      have := pow_le_pow_left₀ hinv0 hinvLam 2
      exact mul_le_mul hs_le this (by positivity) hεs.le
    have h4 : 12 * W.CWall * tiltScaleAt pd j * (1 / Lam) ^ 2 * ((1 + εs) / (1 - εs)) ≤
        12 * W.CWall * (εs * εs ^ 2) * (5 / 3) := by
      have h5 : 12 * W.CWall * tiltScaleAt pd j * (1 / Lam) ^ 2 ≤ 12 * W.CWall * (εs * εs ^ 2) := by
        have := mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ 12 * W.CWall)
        linarith [this]
      exact mul_le_mul h5 hq hq0 (by positivity)
    have h6 : εs ^ 2 ≤ 1 / 16 := by cega
    have h7 : 12 * W.CWall * (εs * εs ^ 2) * (5 / 3) ≤ 2 * W.CWall * εs := by
      have e1 : 12 * W.CWall * (εs * εs ^ 2) * (5 / 3) = 20 * (W.CWall * εs) * εs ^ 2 := by ring
      have e2 : 20 * (W.CWall * εs) * εs ^ 2 ≤ 20 * (W.CWall * εs) * (1 / 16) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have e3 : 0 ≤ W.CWall * εs := by positivity
      linarith
    linarith
  have hdomA : 2 * (L.kRhoRate + L.kLogPRate) ≤ L.kARate := hDom.kARate_dom
  have hCalG : 8 ≤ L.kCalG := by
    have := hDom.kCalG_dom
    linarith [hW.Cvth_gt]
  have hLogP : 2 * L.kCalG * (2 * W.CWall) ≤ L.kLogPRate := by
    refine le_trans ?_ hDom.kLogPRate_dom
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hL.kCalG_pos])
    exact le_max_of_le_right (le_max_left _ _)
  have hCT : 2 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hKR : 0 ≤ L.kRhoRate := hL.kRhoRate_pos.le
  have hLogP32 : 32 * W.CWall ≤ L.kLogPRate := by
    have h8 : 2 * 8 * (2 * W.CWall) ≤ 2 * L.kCalG * (2 * W.CWall) := by cas
    linarith
  have hAR : 2 * L.kRhoRate + 64 * W.CWall ≤ L.kARate := by linarith
  have hCTe : 0 ≤ W.CT * εs := by positivity
  have hfinal : L.kRhoRate * W.CT * εs + 2 * W.CWall * εs ≤ L.kARate * W.CT * εs := by
    have h1 : (2 * L.kRhoRate + 64 * W.CWall) * (W.CT * εs) ≤ L.kARate * (W.CT * εs) :=
      mul_le_mul_of_nonneg_right hAR hCTe
    have h2 : 2 * W.CWall * εs ≤ 64 * W.CWall * (W.CT * εs) := by
      have h21 : W.CWall * εs * 2 ≤ W.CWall * εs * W.CT :=
        mul_le_mul_of_nonneg_left hCT (by positivity)
      have h22 : 0 ≤ W.CWall * εs * W.CT := by positivity
      have e4 : 64 * W.CWall * (W.CT * εs) = 64 * (W.CWall * εs * W.CT) := by ring
      rw [e4]
      linarith
    have h3 : 0 ≤ L.kRhoRate * (W.CT * εs) := mul_nonneg hKR hCTe
    have e1 : L.kRhoRate * W.CT * εs = L.kRhoRate * (W.CT * εs) := by ring
    have e2 : L.kARate * W.CT * εs = L.kARate * (W.CT * εs) := by ring
    rw [e1, e2]
    linarith
  rw [add_mul]
  linarith

end StageAux
end Skeleton
end AffineCore
