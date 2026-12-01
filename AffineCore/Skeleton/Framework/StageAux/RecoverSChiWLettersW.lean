/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.RecoverSChiWGlue
import AffineCore.Skeleton.Framework.StageAux.SteerLetterLin
import AffineCore.Skeleton.Framework.StageAux.ChiWInputs

/-!
# The shear windows of the steer from the letters

The shear half of `ChiWLetterFacts`: in standing, with `chi1` within `kChi1 εs` of `1` and the
tolerances bounded by their linear letter terms, the lower shear window `wT` is small, the covector
windows `chiTlo ≥ 4/5` and `chilod ≥ 3/4` are positive, and the upper shear window `Whid` is at most
`1 + cLam + kOmegaPrev εs` (`core`). The last theorems compare these windows with the recovered
edges `wLoR`, `wSharpLoR` and `wHiR` of the steer boxes. `arith` is the arithmetic core.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSChiWLettersW

open Leaves BoxesGeneric SteerBoxesState RecoverSChiWGlue StageAnalysis Protocol

/-- If `z ≥ 1 - x` with `0 ≤ x ≤ 1/8`, then `z (1 + 8x/7) ≥ 1`. -/
private theorem one_le_mul_of_ge_one_sub {z x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) (hz : 1 - x ≤ z) :
    1 ≤ z * (1 + 8 / 7 * x) := by nlinarith

/-- If `z ≥ 1 - x` with `0 ≤ x ≤ 1/8` and `c ≥ 0`, then `c / z ≤ c (1 + 8x/7)`. -/
private theorem div_le_of_ge_one_sub {c z x : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8)
    (hz : 1 - x ≤ z) : c / z ≤ c * (1 + 8 / 7 * x) := by
  have hzpos : 0 < z := by linarith
  rw [div_le_iff₀ hzpos]
  have := one_le_mul_of_ge_one_sub hx0 hx hz
  nlinarith

/-- In standing, the steer box constants that enter the shear windows, read off the letters. -/
private theorem consts_eq (d : LeafData) (hst : GenStanding d) :
    d.cS.chiRatLoA = 1 / 2 ∧ d.cS.chiRatHiA = 2 ∧ d.cS.wLoR = -(d.L.kOmegaPrev * d.epsS) ∧
      d.cS.wSharpLoR = -(d.L.kOmegaPrev * d.epsS) ∧
      d.cS.wHiR = 1 + d.P.cLam + d.L.kOmegaPrev * d.epsS ∧ |d.cS.vthTopLoA| ≤ 1 ∧
      d.cS.vthTopHiA = 2 * d.W.Cvth ∧
      d.cS.carried.rhoDriftPrevA = 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) ∧
      d.cB.omPrevR = d.L.kBlendPrev * d.epsS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hst.hcSeq]; rfl) | (rw [hst.hcBeq]; rfl) |
      (rw [hst.hcSeq]; dsimp only [SteerBoxConsts.ofLetters]; norm_num)

/-- In standing, `0 < εs ≤ 1/2` and the letters that enter the shear windows have the needed
signs. -/
private theorem letters_nonneg (d : LeafData) (hst : GenStanding d) :
    0 < d.epsS ∧ d.epsS ≤ 1 / 2 ∧ 0 ≤ d.L.kBlendPrev ∧ 0 ≤ d.L.kE4 ∧ 0 ≤ d.L.kChi1 ∧
      0 ≤ d.L.kE23 ∧ 0 ≤ d.L.kOmegaPrev ∧ 0 ≤ d.L.aPrevLin d.W ∧ 0 ≤ d.L.dKapLin d.W ∧
      0 ≤ StageLetters.d2Lin d.W d.P ∧ 0 ≤ d.L.wTLin d.W d.P ∧ 1 < d.W.Cvth ∧ 0 < d.W.CW ∧
      0 < d.P.cLam := by
  have hL := hst.hL
  have hW := hst.hW
  have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have h1 : 0 ≤ d.L.aPrevLin d.W := by
    unfold StageLetters.aPrevLin
    have := hL.kEpsA_pos; have := hL.kARate_pos; positivity
  have h2 : 0 ≤ d.L.dKapLin d.W := by
    unfold StageLetters.dKapLin
    have := hL.kRhoIncr_pos; have := hL.kRhoRate_pos; positivity
  have h3 : 0 ≤ StageLetters.d2Lin d.W d.P := by
    unfold StageLetters.d2Lin
    have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; positivity
  have h4 : 0 ≤ d.L.wTLin d.W d.P := by
    unfold StageLetters.wTLin
    have := hL.kBlendPrev_pos; have := hL.kE4_pos; positivity
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  exact ⟨hst.hεs, hst.hsmall.epss_le_half, hL.kBlendPrev_pos.le, hL.kE4_pos.le, hL.kChi1_pos.le,
    hL.kE23_pos.le, hL.kOmegaPrev_pos.le, h1, h2, h3, h4, hW.Cvth_gt, hCW, hst.hP.cLam_pos⟩

/-- In standing, the sum of the linear letter terms times `εs` is at most `1/8`. -/
private theorem smallness (d : LeafData) (hst : GenStanding d) :
    d.L.aPrevLin d.W * d.epsS + d.L.dKapLin d.W * d.epsS + StageLetters.d2Lin d.W d.P * d.epsS +
        d.L.kE4 * d.epsS + d.L.kChi1 * d.epsS + 4 * (d.L.wTLin d.W d.P * d.epsS) +
        6 * (d.L.kE23 * d.epsS) + d.W.Cvth ^ 2 * d.epsS ≤ 1 / 8 := by
  have h := hst.hsmall.chiW_small
  obtain ⟨hε, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := letters_nonneg d hst
  have hA : 0 ≤ d.L.kEpsA * d.epsS := mul_nonneg hst.hL.kEpsA_pos.le hε.le
  have hR : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by
    have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
    have := hst.hL.kARate_pos; positivity
  nlinarith [h]

/-- In standing, each linear letter term times `εs` is at most `1/8`. -/
private theorem small_parts (d : LeafData) (hst : GenStanding d) :
    d.L.aPrevLin d.W * d.epsS ≤ 1 / 8 ∧ d.L.dKapLin d.W * d.epsS ≤ 1 / 8 ∧
      StageLetters.d2Lin d.W d.P * d.epsS ≤ 1 / 8 ∧ d.L.kE4 * d.epsS ≤ 1 / 8 ∧
      d.L.kChi1 * d.epsS + 4 * (d.L.wTLin d.W d.P * d.epsS) + 6 * (d.L.kE23 * d.epsS) ≤ 1 / 8 ∧
      d.W.Cvth ^ 2 * d.epsS ≤ 1 / 8 := by
  have hsm := smallness d hst
  obtain ⟨hε, -, -, hKE0, hK10, hKE230, -, hA0, hK0, hD0, hW0, hC, -, -⟩ := letters_nonneg d hst
  have h1 := mul_nonneg hA0 hε.le
  have h2 := mul_nonneg hK0 hε.le
  have h3 := mul_nonneg hD0 hε.le
  have h4 := mul_nonneg hKE0 hε.le
  have h5 := mul_nonneg hK10 hε.le
  have h6 := mul_nonneg hW0 hε.le
  have h7 := mul_nonneg hKE230 hε.le
  have h8 : 0 ≤ d.W.Cvth ^ 2 * d.epsS := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- In standing, `0 ≤ dKap ≤ dKapLin εs ≤ 1/8`. -/
private theorem dKap_le_lin (d : LeafData) (hst : GenStanding d) :
    0 ≤ dKap d.cS ∧ dKap d.cS ≤ d.L.dKapLin d.W * d.epsS ∧ d.L.dKapLin d.W * d.epsS ≤ 1 / 8 := by
  obtain ⟨-, -, -, -, -, -, -, hrho, -⟩ := consts_eq d hst
  have hsm := hst.hsmall.rhoSteer_small
  obtain ⟨hε, -, -, -, -, -, -, _, _, _, _, _, -, -⟩ := letters_nonneg d hst
  have h0 : 0 ≤ d.cS.carried.rhoDriftPrevA := by
    rw [hrho]; have := hst.hL.kRhoIncr_pos; have := hst.hL.kRhoRate_pos
    have hCT : 0 < d.W.CT := by unfold StageWindows.CT; linarith [hst.hW.CS_gt]
    positivity
  have h1 : d.cS.carried.rhoDriftPrevA ≤ 1 / 2 := by rw [hrho]; linarith
  obtain ⟨hk0, hk⟩ := SteerLetterLin.dKap_window d.cS h0 h1
  have heq : 2 * d.cS.carried.rhoDriftPrevA = d.L.dKapLin d.W * d.epsS := by
    rw [hrho]; unfold StageLetters.dKapLin; ring
  obtain ⟨-, hK8, -⟩ := small_parts d hst
  exact ⟨hk0, by linarith, hK8⟩

/-- In standing, the angle bound `thetaA` lies in `[0, 3 Cvth tiltScale]`. -/
theorem thetaA_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ thetaA d.cS d.pd d.j ∧ thetaA d.cS d.pd d.j ≤ 3 * d.W.Cvth * tiltScaleAt d.pd d.j := by
  obtain ⟨-, -, -, -, -, hlo, hhi, -, -⟩ := consts_eq d hst
  have hs : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  rw [SteerLetterLin.thetaA_eq, hhi, abs_of_nonneg hs]
  have h0 : 0 ≤ |d.cS.vthTopLoA| + |2 * d.W.Cvth| := by positivity
  refine ⟨mul_nonneg h0 hs, mul_le_mul_of_nonneg_right ?_ hs⟩
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * d.W.Cvth)]
  linarith

/-- In standing, `thetaA^2 ≤ 9 Cvth^2 εs^2 ≤ 3/5`. -/
private theorem thetaA_sq_le (d : LeafData) (hst : GenStanding d) :
    thetaA d.cS d.pd d.j ^ 2 ≤ 9 * d.W.Cvth ^ 2 * d.epsS ^ 2 ∧
      9 * d.W.Cvth ^ 2 * d.epsS ^ 2 ≤ 3 / 5 := by
  obtain ⟨hθ0, hθ⟩ := thetaA_le d hst
  have hs : 0 ≤ tiltScaleAt d.pd d.j := (hst.boxFacts.scales.tilt d.j le_rfl).le
  have hsε := SteerCoreBudgets.tiltScale_le_eps d hst
  obtain ⟨hε, hεh, -, -, -, -, -, _, _, _, _, hC, -, -⟩ := letters_nonneg d hst
  obtain ⟨-, -, -, -, -, hCv⟩ := small_parts d hst
  constructor
  · have h1 : thetaA d.cS d.pd d.j ≤ 3 * d.W.Cvth * d.epsS :=
      hθ.trans (mul_le_mul_of_nonneg_left hsε (by positivity))
    have h2 := pow_le_pow_left₀ hθ0 h1 2
    have : (3 * d.W.Cvth * d.epsS) ^ 2 = 9 * d.W.Cvth ^ 2 * d.epsS ^ 2 := by ring
    linarith [h2, this.symm.le, this.le]
  · nlinarith

/-- In standing, the coefficient tolerances satisfy `0 ≤ dC1 ≤ dKap + thetaA^2`,
`0 ≤ dC2 ≤ aPrevTolA + 2 dKap`, `dC3 = dKap` and `aPrevTolA ≤ 1/8`. -/
private theorem dC_bounds (d : LeafData) (hst : GenStanding d) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) :
    0 ≤ dC1 d.cS d.pd d.j ∧ dC1 d.cS d.pd d.j ≤ dKap d.cS + thetaA d.cS d.pd d.j ^ 2 ∧
      0 ≤ dC2 d.cS ∧ dC2 d.cS ≤ d.cS.carried.aPrevTolA + 2 * dKap d.cS ∧
      dC3 d.cS = dKap d.cS ∧ d.cS.carried.aPrevTolA ≤ 1 / 8 := by
  obtain ⟨hk0, hk, hk8⟩ := dKap_le_lin d hst
  obtain ⟨_, -, -, -, -, -, -, _, _, _, _, _, -, -⟩ := letters_nonneg d hst
  obtain ⟨hA8, -, -, -, -, -⟩ := small_parts d hst
  have ha1 : d.cS.carried.aPrevTolA ≤ 1 := by linarith
  have hk1 : dKap d.cS ≤ 1 := by linarith
  refine ⟨?_, SteerLetterLin.dC1_le d.cS d.pd d.j hk1, ?_, SteerLetterLin.dC2_le d.cS ha1 hk0, rfl,
    haA.trans hA8⟩
  · unfold dC1; positivity
  · unfold dC2; positivity

/-- In standing with `0 < chi1 ≤ 1 + kChi1 εs`, `d1Of ≤ 18/5 kE23 εs`. -/
private theorem d1_le (d : LeafData) (hst : GenStanding d) (hχ0 : 0 < steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) :
    d1Of d ≤ 18 / 5 * (d.L.kE23 * d.epsS) := by
  obtain ⟨-, hhiA, -, -, -, -, -, -, -⟩ := consts_eq d hst
  obtain ⟨hε, -, -, -, -, -, -, _, _, _, hW0, hC, hCW, -⟩ := letters_nonneg d hst
  have hE := ChiWInputs.E2hiSt_div_Gam_le d hst
  have hdom := hst.hDom.kE23_dom
  obtain ⟨-, -, -, -, hj5, -⟩ := small_parts d hst
  have hχ1 : d.L.kChi1 * d.epsS ≤ 1 / 8 := by
    linarith [mul_nonneg hW0 hε.le, mul_nonneg hst.hL.kE23_pos.le hε.le]
  unfold d1Of
  rw [hhiA]
  have heq : 2 * steerChi1 d.pd d.j * OldStrainSteer.E2hiSt d.cS d.pd d.j /
      (Readout.stageSetup d.pd d.j).inp.Gam = 2 * (steerChi1 d.pd d.j *
        (OldStrainSteer.E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam)) := by ring
  rw [heq]
  have hpos : 0 ≤ 16 * d.W.CW * d.W.Cvth * d.epsS := by positivity
  have h1 : steerChi1 d.pd d.j *
      (OldStrainSteer.E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam) ≤
      (1 + 1 / 8) * (16 * d.W.CW * d.W.Cvth * d.epsS) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right hdom hε.le
  nlinarith [mul_nonneg (mul_nonneg hCW.le (by linarith : (0 : ℝ) ≤ d.W.Cvth)) hε.le]

/-- If `z ≥ 1 - u` with `0 ≤ u ≤ 1/5` and `c ≥ 0`, then `c / z ≤ c (1 + 5u/4)`. -/
private theorem div_le_of_ge_one_sub_fifth {c z u : ℝ} (hc : 0 ≤ c) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 5)
    (hz : 1 - u ≤ z) : c / z ≤ c * (1 + 5 / 4 * u) := by
  have hzpos : 0 < z := by linarith
  rw [div_le_iff₀ hzpos]
  have : 1 ≤ z * (1 + 5 / 4 * u) := by nlinarith
  nlinarith

/-- The arithmetic core of the shear windows: under the stated bounds on the tolerances,
`0 ≤ wT ≤ W`, `cT ≥ 4/5`, `cd ≥ 3/4` and `Wh ≤ 1 + cLam + KOε`. -/
private theorem arith {χ κ A a c1 c2 d3 D2 D1 ℓ wT cT WT cd Wh cLam BE aE kE DE AE W E e₁ KOε ε : ℝ}
    (hεh : ε ≤ 1 / 2) (hcLam : 0 ≤ cLam) (hBE : 0 ≤ BE)
    (hE0 : 0 ≤ E) (he10 : 0 ≤ e₁)
    (hWexp : W = BE + 8 * aE + 16 * kE + DE)
    (hjoint : AE + kE + DE + aE + e₁ + 4 * W + 6 * E ≤ 1 / 8)
    (hχ0 : 0 < χ) (hχlo : 1 - e₁ ≤ χ) (hk0 : 0 ≤ κ) (hk : κ ≤ kE)
    (hA0 : 0 ≤ A) (hA : A ≤ AE) (ha0 : 0 ≤ a) (ha : a ≤ aE) (hc1 : c1 ≤ 3 / 4)
    (hc2_0 : 0 ≤ c2) (hc2 : c2 ≤ A + 2 * κ) (hd3_0 : 0 ≤ d3) (hd3 : d3 ≤ a + 9 / 8 * κ)
    (hD2_0 : 0 ≤ D2) (hD2 : D2 ≤ DE) (hD1 : D1 ≤ 18 / 5 * E) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ ε)
    (hdom : 2 * (BE + AE + 4 * kE + aE + 2 * e₁ + 4 * W + 6 * E + DE + 9 * ε +
      cLam * (2 * (AE + 3 * kE) + 12 * (W + 2 * E))) ≤ KOε)
    (hwT_eq : wT = BE + ((1 + c2) * d3 / (1 / 2 * χ) + D2))
    (hcT_eq : cT = χ - ((1 + c1) * wT + D1))
    (hWT_eq : WT = BE + ((1 + c2) * (1 + d3) / cT + D2))
    (hcd_eq : cd = cT - ((1 + c1) * wT + D1) * ℓ)
    (hWh_eq : Wh = WT + ((1 + c2) / cd + D2) * ℓ + cLam * ((1 + c2) * (1 + κ) * (χ / cd))) :
    0 ≤ wT ∧ wT ≤ W ∧ 4 / 5 ≤ cT ∧ 3 / 4 ≤ cd ∧ Wh ≤ 1 + cLam + KOε := by
  have hAE0 : 0 ≤ AE := by linarith
  have hDE0 : 0 ≤ DE := by linarith
  have hkE0 : 0 ≤ kE := by linarith
  have haE0 : 0 ≤ aE := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hW0 : 0 ≤ W := by rw [hWexp]; linarith only [hBE, haE0, hkE0, hDE0]
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 7 / 4 * W + 18 / 5 * E := ⟨_, rfl⟩
  have hsm := hjoint
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith only [hW0, hE0]
  have hT : T ≤ 3 / 40 := by linarith
  have hxT : e₁ + T ≤ 1 / 8 := by linarith
  have hx2 : e₁ + 3 / 2 * T ≤ 1 / 8 := by linarith
  have he18 : e₁ ≤ 1 / 8 := by linarith only [hsm, hAE0, hkE0, hDE0, haE0, hW0, hE0]
  have hχ78 : 7 / 8 ≤ χ := by linarith only [hχlo, he18]
  have hkE8 : kE ≤ 1 / 8 := by linarith only [hsm, hAE0, hDE0, haE0, he10, hW0, hE0]
  have haE8 : aE ≤ 1 / 8 := by linarith only [hsm, hAE0, hkE0, hDE0, he10, hW0, hE0]
  have hAE8 : AE ≤ 1 / 8 := by linarith only [hsm, haE0, hkE0, hDE0, he10, hW0, hE0]
  have hDE8 : DE ≤ 1 / 8 := by linarith only [hsm, haE0, hkE0, hAE0, he10, hW0, hE0]
  have hA8 : A ≤ 1 / 8 := by linarith only [hA, hAE8]
  have ha8 : a ≤ 1 / 8 := by linarith only [ha, haE8]
  have hk8 : κ ≤ 1 / 8 := by linarith only [hk, hkE8]
  have hD28 : D2 ≤ 1 / 8 := by linarith only [hD2, hDE8]
  have hC2le : 1 + c2 ≤ 11 / 8 := by linarith only [hc2, hA8, hk8]
  have hc2one : (0 : ℝ) ≤ 1 + c2 := by linarith only [hc2_0]
  have hhalfχ : (0 : ℝ) < 1 / 2 * χ := by linarith only [hχ78]
  have hterm0 : 0 ≤ (1 + c2) * d3 / (1 / 2 * χ) :=
    div_nonneg (mul_nonneg hc2one hd3_0) hhalfχ.le
  have hterm : (1 + c2) * d3 / (1 / 2 * χ) ≤ 8 * aE + 16 * kE := by
    rw [div_le_iff₀ hhalfχ]
    have h118 : (0 : ℝ) ≤ 11 / 8 := by norm_num
    have h1 : (1 + c2) * d3 ≤ 11 / 8 * (a + 9 / 8 * κ) := mul_le_mul hC2le hd3 hd3_0 h118
    have hB0 : 0 ≤ 8 * aE + 16 * kE := by linarith only [haE0, hkE0]
    have hχ716 : (7 / 16 : ℝ) ≤ 1 / 2 * χ := by linarith only [hχ78]
    have h2 : (8 * aE + 16 * kE) * (7 / 16) ≤ (8 * aE + 16 * kE) * (1 / 2 * χ) :=
      mul_le_mul_of_nonneg_left hχ716 hB0
    linarith only [h1, h2, ha, hk, haE0, hkE0]
  have hwT0 : 0 ≤ wT := by rw [hwT_eq]; linarith only [hBE, hterm0, hD2_0]
  have hwT : wT ≤ W := by rw [hwT_eq, hWexp]; linarith only [hterm, hD2]
  have hTbound : (1 + c1) * wT + D1 ≤ T := by
    rw [hTdef]
    have hc174 : 1 + c1 ≤ 7 / 4 := by linarith only [hc1]
    have h740 : (0 : ℝ) ≤ 7 / 4 := by norm_num
    have : (1 + c1) * wT ≤ 7 / 4 * W := mul_le_mul hc174 hwT hwT0 h740
    linarith only [this, hD1]
  have hcT_ge : χ - T ≤ cT := by rw [hcT_eq]; linarith only [hTbound]
  have hcT_ge' : 1 - (e₁ + T) ≤ cT := by linarith only [hcT_ge, hχlo]
  have hcT45 : 4 / 5 ≤ cT := by linarith only [hcT_ge', hxT]
  have hcd_ge : χ - 3 / 2 * T ≤ cd := by
    rw [hcd_eq]
    have h1 : ((1 + c1) * wT + D1) * ℓ ≤ T * ε :=
      (mul_le_mul_of_nonneg_right hTbound hℓ0).trans (mul_le_mul_of_nonneg_left hℓ hT0)
    have h2 : T * ε ≤ T * (1 / 2) := mul_le_mul_of_nonneg_left hεh hT0
    linarith only [h1, h2, hcT_ge]
  have hcd34 : 3 / 4 ≤ cd := by linarith only [hcd_ge, hχ78, hT]
  have hx0 : 0 ≤ e₁ + T := by linarith only [he10, hT0]
  have hy_def : (1 + c2) * (1 + d3) ≤ 1 + (A + 11 / 8 * a + 71 / 20 * κ) := by
    have hA2κ : 0 ≤ A + 2 * κ := by linarith only [hA0, hk0]
    have hA2κ' : A + 2 * κ ≤ 3 / 8 := by linarith only [hA8, hk8]
    have haκ0 : 0 ≤ a + 9 / 8 * κ := by linarith only [ha0, hk0]
    have hp1 : c2 * d3 ≤ (A + 2 * κ) * (a + 9 / 8 * κ) := mul_le_mul hc2 hd3 hd3_0 hA2κ
    have hp2 : (A + 2 * κ) * (a + 9 / 8 * κ) ≤ 3 / 8 * (a + 9 / 8 * κ) :=
      mul_le_mul_of_nonneg_right hA2κ' haκ0
    have hexp : (1 + c2) * (1 + d3) = 1 + c2 + d3 + c2 * d3 := by ring
    rw [hexp]; linarith only [hp1, hp2, hc2, hd3, hk0]
  have hy0 : 0 ≤ A + 11 / 8 * a + 71 / 20 * κ := by linarith only [hA0, ha0, hk0]
  have hy34 : A + 11 / 8 * a + 71 / 20 * κ ≤ 3 / 4 := by linarith only [hA8, ha8, hk8]
  have hfrac1 : (1 + c2) * (1 + d3) / cT ≤
      (1 + (A + 11 / 8 * a + 71 / 20 * κ)) * (1 + 8 / 7 * (e₁ + T)) := by
    have hd3' : (0 : ℝ) ≤ 1 + d3 := by linarith only [hd3_0]
    have hnum0 : 0 ≤ (1 + c2) * (1 + d3) := mul_nonneg hc2one hd3'
    have hM0 : (0 : ℝ) ≤ 1 + 8 / 7 * (e₁ + T) := by linarith only [hx0]
    have h1 : (1 + c2) * (1 + d3) / cT ≤ (1 + c2) * (1 + d3) * (1 + 8 / 7 * (e₁ + T)) :=
      div_le_of_ge_one_sub hnum0 hx0 hxT hcT_ge'
    have h2 : (1 + c2) * (1 + d3) * (1 + 8 / 7 * (e₁ + T)) ≤
        (1 + (A + 11 / 8 * a + 71 / 20 * κ)) * (1 + 8 / 7 * (e₁ + T)) :=
      mul_le_mul_of_nonneg_right hy_def hM0
    exact h1.trans h2
  have hWT : WT ≤ 1 + BE + (A + 11 / 8 * a + 71 / 20 * κ) + 2 * (e₁ + T) + D2 := by
    rw [hWT_eq]
    have hxy := mul_le_mul_of_nonneg_left hy34 hx0
    have hexp : (1 + (A + 11 / 8 * a + 71 / 20 * κ)) * (1 + 8 / 7 * (e₁ + T)) =
        1 + (A + 11 / 8 * a + 71 / 20 * κ) + 8 / 7 * (e₁ + T) +
          8 / 7 * ((e₁ + T) * (A + 11 / 8 * a + 71 / 20 * κ)) := by ring
    linarith only [hfrac1, hexp, hxy, hx0]
  have hC2_0' : (0 : ℝ) ≤ 1 + c2 := hc2one
  have hx2_0 : 0 ≤ e₁ + 3 / 2 * T := by linarith only [he10, hT0]
  have hcd1 : 1 - (e₁ + 3 / 2 * T) ≤ cd := by linarith only [hcd_ge, hχlo]
  have hM2 : (0 : ℝ) ≤ 1 + 8 / 7 * (e₁ + 3 / 2 * T) := by linarith only [hx2_0]
  have hfrac2a : (1 + c2) / cd ≤ (1 + c2) * (1 + 8 / 7 * (e₁ + 3 / 2 * T)) :=
    div_le_of_ge_one_sub hC2_0' hx2_0 hx2 hcd1
  have hfrac2b : (1 + c2) * (1 + 8 / 7 * (e₁ + 3 / 2 * T)) ≤
      11 / 8 * (1 + 8 / 7 * (e₁ + 3 / 2 * T)) := mul_le_mul_of_nonneg_right hC2le hM2
  have hfrac2 : (1 + c2) / cd ≤ 11 / 8 * (1 + 8 / 7 * (e₁ + 3 / 2 * T)) := hfrac2a.trans hfrac2b
  have hterm2 : ((1 + c2) / cd + D2) * ℓ ≤ 2 * ε := by
    have h1 : (1 + c2) / cd + D2 ≤ 2 := by linarith only [hfrac2, hx2, hD28]
    have hcd0 : (0 : ℝ) ≤ cd := by linarith only [hcd34]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    exact mul_le_mul h1 hℓ hℓ0 h2
  have hT32 : (0 : ℝ) ≤ 3 / 2 * T := by linarith only [hT0]
  have hu0 : 0 ≤ 3 / 2 * T / χ := div_nonneg hT32 hχ0.le
  have hu : 3 / 2 * T / χ ≤ 1 / 5 := by rw [div_le_iff₀ hχ0]; linarith only [hT, hχ78]
  have hfrac3 : χ / cd ≤ 1 + 15 / 7 * T := by
    have hz : 1 - 3 / 2 * T / χ ≤ cd / χ := by
      rw [le_div_iff₀ hχ0]
      have : (1 - 3 / 2 * T / χ) * χ = χ - 3 / 2 * T := by field_simp
      rw [this]; exact hcd_ge
    have h1 : χ / cd = 1 / (cd / χ) := by field_simp
    rw [h1]
    refine (div_le_of_ge_one_sub_fifth zero_le_one hu0 hu hz).trans ?_
    rw [one_mul]
    have hT157 : (0 : ℝ) ≤ 15 / 7 * T := by linarith only [hT0]
    have h3 : 15 / 7 * T * (7 / 8) ≤ 15 / 7 * T * χ := mul_le_mul_of_nonneg_left hχ78 hT157
    have h4 : 5 / 4 * (3 / 2 * T / χ) = (15 / 8 * T) / χ := by ring
    rw [h4, add_le_add_iff_left, div_le_iff₀ hχ0]
    linarith only [h3]
  have hC23 : (1 + c2) * (1 + κ) ≤ 1 + (A + 27 / 8 * κ) := by
    have hp1 : c2 * κ ≤ (A + 2 * κ) * κ := mul_le_mul_of_nonneg_right hc2 hk0
    have hA2κ' : A + 2 * κ ≤ 3 / 8 := by linarith
    have hp2 : (A + 2 * κ) * κ ≤ 3 / 8 * κ := mul_le_mul_of_nonneg_right hA2κ' hk0
    have hexp : (1 + c2) * (1 + κ) = 1 + c2 + κ + c2 * κ := by ring
    rw [hexp]; linarith only [hp1, hp2, hc2]
  have hy3_0 : 0 ≤ A + 27 / 8 * κ := by linarith only [hA0, hk0]
  have hy3 : A + 27 / 8 * κ ≤ 11 / 20 := by linarith only [hA8, hk8]
  have hterm3 : cLam * ((1 + c2) * (1 + κ) * (χ / cd)) ≤
      cLam * (1 + (A + 27 / 8 * κ + 10 / 3 * T)) := by
    have hcd0 : (0 : ℝ) ≤ cd := by linarith only [hcd34]
    have hq0 : 0 ≤ χ / cd := div_nonneg hχ0.le hcd0
    have hy31 : (0 : ℝ) ≤ 1 + (A + 27 / 8 * κ) := by linarith only [hy3_0]
    have h1 : (1 + c2) * (1 + κ) * (χ / cd) ≤ (1 + (A + 27 / 8 * κ)) * (1 + 15 / 7 * T) :=
      mul_le_mul hC23 hfrac3 hq0 hy31
    have h2 : (1 + (A + 27 / 8 * κ)) * (1 + 15 / 7 * T) ≤ 1 + (A + 27 / 8 * κ + 10 / 3 * T) := by
      have hp := mul_le_mul_of_nonneg_left hy3 hT0
      have hexp : (1 + (A + 27 / 8 * κ)) * (1 + 15 / 7 * T) =
          1 + (A + 27 / 8 * κ) + 15 / 7 * T + 15 / 7 * (T * (A + 27 / 8 * κ)) := by ring
      rw [hexp]; linarith only [hp, hT0]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hcLam
  have hAc : cLam * A ≤ cLam * AE := mul_le_mul_of_nonneg_left hA hcLam
  have hκc : cLam * κ ≤ cLam * kE := mul_le_mul_of_nonneg_left hk hcLam
  have hc1 : 0 ≤ cLam * AE := mul_nonneg hcLam hAE0
  have hc2' : 0 ≤ cLam * kE := mul_nonneg hcLam hkE0
  have hc3 : 0 ≤ cLam * W := mul_nonneg hcLam hW0
  have hc4 : 0 ≤ cLam * E := mul_nonneg hcLam hE0
  have hsum := add_le_add (add_le_add hWT hterm2) hterm3
  refine ⟨hwT0, hwT, hcT45, hcd34, ?_⟩
  rw [hWh_eq]
  refine hsum.trans ?_
  rw [hTdef]
  have hexp : cLam * (1 + (A + 27 / 8 * κ + 10 / 3 * (7 / 4 * W + 18 / 5 * E))) =
      cLam + cLam * A + 27 / 8 * (cLam * κ) + 35 / 6 * (cLam * W) + 12 * (cLam * E) := by ring
  rw [hexp]
  have hexp2 : cLam * (2 * (AE + 3 * kE) + 12 * (W + 2 * E)) =
      2 * (cLam * AE) + 6 * (cLam * kE) + 12 * (cLam * W) + 24 * (cLam * E) := by ring
  rw [hexp2] at hdom
  linarith only [hdom, hAc, hκc, hc1, hc2', hc3, hc4, hA, ha, hk, hD2, hε0, hBE, haE0, hkE0,
    hDE0, hE0, he10, hAE0, hW0, hcLam, hWexp]

/-- In standing, the shear and covector windows of the letters satisfy `0 ≤ wT ≤ wTLin εs`,
`chiTlo ≥ 4/5`, `chilod ≥ 3/4` and `Whid ≤ 1 + cLam + kOmegaPrev εs`. -/
theorem core (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    0 ≤ wTOf d a₁ ∧ wTOf d a₁ ≤ d.L.wTLin d.W d.P * d.epsS ∧
      4 / 5 ≤ chiTloOf d a₁ ∧ 3 / 4 ≤ chilodOf d a₁ ∧
      WhidOf d a₁ ≤ 1 + d.P.cLam + d.L.kOmegaPrev * d.epsS := by
  obtain ⟨hloA, -, -, -, -, -, -, -, hw0⟩ := consts_eq d hst
  obtain ⟨hε, hεh, hKB0, hKE0, hK10, hKE230, _, hA0, hK0, hD0, _, hC, _, hcLam⟩ :=
    letters_nonneg d hst
  obtain ⟨hk0, hk, hk8⟩ := dKap_le_lin d hst
  obtain ⟨_, hC1, hC2_0, hC2, hC3, _⟩ := dC_bounds d hst haA0 haA
  obtain ⟨hθ2, hθ2'⟩ := thetaA_sq_le d hst
  have hd1 := d1_le d hst hχ0 hχhi
  obtain ⟨-, -, -, hE4ε, _, -⟩ := small_parts d hst
  have hsm := smallness d hst
  have hdom3 := mul_le_mul_of_nonneg_right hst.hDom.kOmegaPrev_dom3 hε.le
  have hd3_0 : 0 ≤ d3Of d a₁ := by
    unfold d3Of; rw [hC3]; have := mul_nonneg ha0 hk0; linarith only [this, ha0, hk0]
  have hd3 : d3Of d a₁ ≤ a₁ + 9 / 8 * dKap d.cS := by
    unfold d3Of; rw [hC3]
    have := mul_le_mul_of_nonneg_right (ha1.trans hE4ε) hk0
    linarith only [this]
  have hc1le : dC1 d.cS d.pd d.j ≤ 3 / 4 := by linarith only [hC1, hk, hk8, hθ2, hθ2']
  have hℓ_eq : (Readout.stageSetup d.pd d.j).inp.steerLen - 1 =
      1 / (Readout.stageSetup d.pd d.j).inp.Lam := by rw [ChiWInputs.steerLen_eq d]; ring
  have hℓ0 : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen - 1 := by
    rw [hℓ_eq]; exact (one_div_pos.2 (SteerCoreBudgets.inp_Lam_pos d hst)).le
  have hℓ : (Readout.stageSetup d.pd d.j).inp.steerLen - 1 ≤ d.epsS := by
    rw [hℓ_eq]; exact ChiWInputs.inv_Lam_le_eps d hst
  have hμ : (Readout.stageSetup d.pd d.j).inp.lamMax /
      ((Readout.stageSetup d.pd d.j).inp.Lam *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) = d.P.cLam := by
    rw [ChiWInputs.lamMax_eq d hst]
    have hΛ := SteerCoreBudgets.inp_Lam_pos d hst
    have hsin : 0 < Real.sin (tiltScaleAt d.pd d.j) := by
      have hs := hst.boxFacts.scales.tilt d.j le_rfl
      have hsε := SteerCoreBudgets.tiltScale_le_eps d hst
      exact Real.sin_pos_of_pos_of_lt_pi hs (by linarith only [Real.pi_gt_three, hsε, hεh])
    change d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * Real.sin (tiltScaleAt d.pd d.j) /
      ((Readout.stageSetup d.pd d.j).inp.Lam * Real.sin (tiltScaleAt d.pd d.j)) = d.P.cLam
    field_simp
  have hwT_eq : wTOf d a₁ = d.L.kBlendPrev * d.epsS +
      ((1 + dC2 d.cS) * d3Of d a₁ / (1 / 2 * steerChi1 d.pd d.j) + d2Of d (ZhiOf d)) := by
    unfold wTOf; rw [hloA, hw0]; ring
  have hcT_eq : chiTloOf d a₁ =
      steerChi1 d.pd d.j - ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) := by
    unfold chiTloOf; ring
  have hWT_eq : WTOf d a₁ = d.L.kBlendPrev * d.epsS +
      ((1 + dC2 d.cS) * (1 + d3Of d a₁) / chiTloOf d a₁ + d2Of d (ZhiOf d)) := by
    unfold WTOf; rw [hw0]; ring
  have hcd_eq : chilodOf d a₁ = chiTloOf d a₁ -
      ((1 + dC1 d.cS d.pd d.j) * wTOf d a₁ + d1Of d) *
        ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) := rfl
  have hWh_eq : WhidOf d a₁ = WTOf d a₁ + ((1 + dC2 d.cS) / chilodOf d a₁ + d2Of d (ZhiOf d)) *
      ((Readout.stageSetup d.pd d.j).inp.steerLen - 1) +
      d.P.cLam * ((1 + dC2 d.cS) * (1 + dKap d.cS) * (steerChi1 d.pd d.j / chilodOf d a₁)) := by
    unfold WhidOf; rw [hμ, hC3]; ring
  have hWexp : d.L.wTLin d.W d.P * d.epsS = d.L.kBlendPrev * d.epsS + 8 * (d.L.kE4 * d.epsS) +
      16 * (d.L.dKapLin d.W * d.epsS) + StageLetters.d2Lin d.W d.P * d.epsS := by
    unfold StageLetters.wTLin; ring
  have hjoint' : d.L.aPrevLin d.W * d.epsS + d.L.dKapLin d.W * d.epsS +
      StageLetters.d2Lin d.W d.P * d.epsS + d.L.kE4 * d.epsS + d.L.kChi1 * d.epsS +
      4 * (d.L.wTLin d.W d.P * d.epsS) + 6 * (d.L.kE23 * d.epsS) ≤ 1 / 8 := by
    have : 0 ≤ d.W.Cvth ^ 2 * d.epsS := by positivity
    linarith only [hsm, this]
  have hdom' : 2 * (d.L.kBlendPrev * d.epsS + d.L.aPrevLin d.W * d.epsS +
      4 * (d.L.dKapLin d.W * d.epsS) + d.L.kE4 * d.epsS + 2 * (d.L.kChi1 * d.epsS) +
      4 * (d.L.wTLin d.W d.P * d.epsS) + 6 * (d.L.kE23 * d.epsS) +
      StageLetters.d2Lin d.W d.P * d.epsS + 9 * d.epsS +
      d.P.cLam * (2 * (d.L.aPrevLin d.W * d.epsS + 3 * (d.L.dKapLin d.W * d.epsS)) +
        12 * (d.L.wTLin d.W d.P * d.epsS + 2 * (d.L.kE23 * d.epsS)))) ≤
      d.L.kOmegaPrev * d.epsS := by linarith
  exact arith hεh hcLam.le (mul_nonneg hKB0 hε.le)
    (mul_nonneg hKE230 hε.le) (mul_nonneg hK10 hε.le)
    hWexp hjoint' hχ0 hχlo hk0 hk haA0 haA ha0 ha1 hc1le hC2_0 hC2
    hd3_0 hd3 hd2_0 hd2 hd1 hℓ0 hℓ hdom' hwT_eq hcT_eq hWT_eq hcd_eq hWh_eq

/-- In standing, the recovered lower shear edge is at most `-wT`. -/
theorem wLoR_le_of (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    d.cS.wLoR ≤ -wTOf d a₁ := by
  obtain ⟨-, hwT, -, -, -⟩ := core d hst hχ0 hχlo hχhi ha0 ha1 haA0 haA hd2_0 hd2
  obtain ⟨-, -, hlo, -, -, -, -, -, -⟩ := consts_eq d hst
  obtain ⟨hε, -, -, -, -, -, -, -, -, -, hW0, -, -, -⟩ := letters_nonneg d hst
  have hdom := mul_le_mul_of_nonneg_right hst.hDom.kOmegaPrev_dom2 hε.le
  have hW := mul_nonneg hW0 hε.le
  rw [hlo]
  linarith

/-- In standing, the recovered lower sharp shear edge is at most `-wT`. -/
theorem wSharpLoR_le_of (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    d.cS.wSharpLoR ≤ -wTOf d a₁ := by
  rw [(consts_eq d hst).2.2.2.1, ← (consts_eq d hst).2.2.1]
  exact wLoR_le_of d hst hχ0 hχlo hχhi ha0 ha1 haA0 haA hd2_0 hd2

/-- In standing, the upper shear window is at most the recovered upper edge `wHiR`. -/
theorem Whid_le_wHiR_of (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    WhidOf d a₁ ≤ d.cS.wHiR := by
  obtain ⟨-, -, -, -, hWh⟩ := core d hst hχ0 hχlo hχhi ha0 ha1 haA0 haA hd2_0 hd2
  obtain ⟨-, -, -, -, hhi, -, -, -, -⟩ := consts_eq d hst
  rw [hhi]; exact hWh

/-- In standing, the lower covector window at the end of the ramp is positive. -/
theorem chiTlo_pos_of (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    0 < chiTloOf d a₁ := by
  obtain ⟨-, -, h, -, -⟩ := core d hst hχ0 hχlo hχhi ha0 ha1 haA0 haA hd2_0 hd2
  linarith

/-- In standing, the lower covector window over the dip is positive. -/
theorem chilod_pos_of (d : LeafData) (hst : GenStanding d) {a₁ : ℝ}
    (hχ0 : 0 < steerChi1 d.pd d.j) (hχlo : 1 - d.L.kChi1 * d.epsS ≤ steerChi1 d.pd d.j)
    (hχhi : steerChi1 d.pd d.j ≤ 1 + d.L.kChi1 * d.epsS) (ha0 : 0 ≤ a₁)
    (ha1 : a₁ ≤ d.L.kE4 * d.epsS) (haA0 : 0 ≤ d.cS.carried.aPrevTolA)
    (haA : d.cS.carried.aPrevTolA ≤ d.L.aPrevLin d.W * d.epsS) (hd2_0 : 0 ≤ d2Of d (ZhiOf d))
    (hd2 : d2Of d (ZhiOf d) ≤ StageLetters.d2Lin d.W d.P * d.epsS) :
    0 < chilodOf d a₁ := by
  obtain ⟨-, -, -, h, -⟩ := core d hst hχ0 hχlo hχhi ha0 ha1 haA0 haA hd2_0 hd2
  linarith

end RecoverSChiWLettersW
end StageAux
end Skeleton
end AffineCore
