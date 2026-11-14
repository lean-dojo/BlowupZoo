/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.LemmaS.Letters
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import CAS.CEGA
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Box constants from the letters

We fill every constant of the boxes of a stage from the windows, the stage letters, the design and
the two error sizes `ε` and `εs`: the confinement constants (`ConfineConsts.ofLetters`), the carried
constants of the older layers (`CarriedConsts.ofLetters` and its steer form), the blend, steer and
core box constants of `BoxesGeneric`, and the growth box constants of `BoxesGrowth`
(`GrowthBoxConsts.ofLetters`). The theorems check that the recovered bands lie strictly inside the
assumed ones (`blendStrict_ofLetters`, `steerStrict_ofLetters`, `Consts.ofLetters_strict`), each
from a clause of the smallness range `SmallEnough` or of the domination `Dominates`, used as it
stands. Two numerical facts about `2 / π` and the integral `I0` are proved here too.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux

open Protocol Protocol.StageSetup LemmaS

namespace BoxesGeneric

/-- The exponent `2π (4 Cvth + 1/2)(4 + 2π + 2 Cphi)` of the top amplitude bound during the steer.
-/
@[expose] def steerPTopExp (W : LemmaSWindows) : ℝ :=
  2 * Real.pi * (4 * W.Cvth + 1 / 2) * (4 + 2 * Real.pi + 2 * W.Cphi)

/-- The cap `4 CW CS (1 + 8 zetaHi)` on the logarithm of the norms during growth. -/
@[expose] def normCapG (W : LemmaSWindows) : ℝ := 4 * W.CW * W.CS * (1 + 8 * W.zetaHi)

/-- The lower confinement bound `1/2` for the length of a covector. -/
@[expose] def confLenLo (_W : LemmaSWindows) : ℝ := 1 / 2

/-- The upper confinement bound `2` for the length of a covector. -/
@[expose] def confLenHi (_W : LemmaSWindows) : ℝ := 2

/-- The frame factor `(hi/lo) (2 + 16 (hi/lo)² max CW CWall)` of the confinement. -/
@[expose] def frameFactor (W : LemmaSWindows) : ℝ :=
  (confLenHi W / confLenLo W) * (2 + 16 * (confLenHi W / confLenLo W) ^ 2 * max W.CW W.CWall)

/-- The frame constant built from the windows, at least `CK`, `CK exp(normCapG)` and
`exp(normCapG) s*` (`frameKOf_ge`). -/
@[expose] def frameKOf (W : LemmaSWindows) : ℝ :=
  let Cbar := max W.CW W.CWall
  let Mom := max (5 / 2 + W.cv) (2 * W.CWall)
  let q := confLenHi W / confLenLo W
  (W.CK * Real.exp (normCapG W) + 3 + 8 * W.CW * W.CS) * frameFactor W ^ 2 +
    W.CK * (2 * q + 8 / 3 * q ^ 3 * Cbar * W.CS) * (2 * q + 4 * q ^ 3 * Cbar) ^ 2 +
    17 / 16 *
      (2 * q + 2 * q ^ 3 * (4 / 3 * Cbar * W.CS + 4 * Cbar) + 2 * q ^ 3 * (1 / 16 + Mom * (5 / 8)))

/-- The confinement constants from the windows: covector lengths in `[1/2, 2]`, squared lengths
above `1/4` and the frame constants. -/
@[expose] def ConfineConsts.ofLetters (W : LemmaSWindows) : ConfineConsts where
  lenLo := confLenLo W
  lenHi := confLenHi W
  z2Lo := 1 / 4
  frameK := frameKOf W
  thetaMax := 2 * Real.exp W.Ghi
  omegaK := 2 * max W.CW W.CWall
  thetaTopK := Real.exp (W.GallHi + steerPTopExp W) + 2
  omTopK := 2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi)
  psiMax := 1

/-- The tolerance `(kClock + 4 kRhoIncr) εs` on the amplitude of the previous layer during growth.
-/
@[expose] def growthAPrevTol (L : StageLetters) (εs : ℝ) : ℝ := (L.kClock + 4 * L.kRhoIncr) * εs

/-- The tolerance on the amplitude of the previous layer during the blend, the growth tolerance plus
`kARate CT εs`. -/
@[expose] def blendAPrevTol (W : LemmaSWindows) (L : StageLetters) (εs : ℝ) : ℝ :=
  growthAPrevTol L εs + L.kARate * W.CT * εs

/-- The tolerance on the amplitude of the previous layer during the steer,
`(1 + blendAPrevTol) exp(kARate CT εs) - 1`. -/
@[expose] def steerAPrevTol (W : LemmaSWindows) (L : StageLetters) (εs : ℝ) : ℝ :=
  (1 + blendAPrevTol W L εs) * Real.exp (L.kARate * W.CT * εs) - 1

/-- The steer tolerance is at most `kEpsA εs`, when `kClock + 4 kRhoIncr + 4 kARate CT ≤ kEpsA`. -/
theorem steerAPrevTol_le_of_ladder {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA) :
    steerAPrevTol W L εs ≤ L.kEpsA * εs := by
  unfold steerAPrevTol blendAPrevTol growthAPrevTol
  set b : ℝ := (L.kClock + 4 * L.kRhoIncr) * εs + L.kARate * W.CT * εs with hb
  set x : ℝ := L.kARate * W.CT * εs with hx
  have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have hx0 : 0 < x := by rw [hx]; have := hL.kARate_pos; positivity
  have hb0 : 0 < b := by
    rw [hb]; have := hL.kClock_pos; have := hL.kRhoIncr_pos; have := hL.kARate_pos; positivity
  have hs := hsmall.aPrevTol_small
  have hbE : b + 3 * x ≤ L.kEpsA * εs := by nlinarith
  have hexp : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_pos hx0]; linarith)
    have h' := (abs_le.mp h).2
    linarith
  have hmain : (1 + b) * Real.exp x - 1 ≤ b + 3 * x := by nlinarith
  linarith

/-- The steer tolerance is at most `kEpsA εs` under the domination of the letters. -/
theorem steerAPrevTol_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) : steerAPrevTol W L εs ≤ L.kEpsA * εs :=
  steerAPrevTol_le_of_ladder hW hL hεs hsmall (by have := hDom.kEpsA_dom2; linarith)

/-- The base tolerance `(kPsi + kPsiG εs) εs` of the stirring angle. -/
@[expose] def psiTolBase (L : StageLetters) (εs : ℝ) : ℝ := (L.kPsi + L.kPsiG * εs) * εs

/-- The carried constants whose drift and amplitude tolerances are `rho` and `a`, with every
admissible bound twice the real one. -/
@[expose] def CarriedConsts.ofTols (W : LemmaSWindows) (ε rho a : ℝ) : CarriedConsts where
  vthOldLoA := W.cvth / 2
  vthOldHiA := 2 * W.Cvth
  vthOldLoR := W.cvth
  vthOldHiR := W.Cvth
  omOldLoA := W.cW / 2
  omOldHiA := 2 * W.CW
  omOldLoR := W.cW
  omOldHiR := W.CW
  aOldTolA := 2 * ε
  aOldTolR := ε
  rhoDriftPrevA := 2 * rho
  rhoDriftPrevR := rho
  aPrevTolA := 2 * a
  aPrevTolR := a

/-- The carried constants of the blend, with the tolerances `(kRhoIncr + kRhoRate CT) εs` and
`blendAPrevTol`. -/
@[expose]
def CarriedConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) (ε εs : ℝ) : CarriedConsts :=
  CarriedConsts.ofTols W ε ((L.kRhoIncr + L.kRhoRate * W.CT) * εs) (blendAPrevTol W L εs)

/-- The carried constants of the steer, with the tolerances `(kRhoIncr + 2 kRhoRate CT) εs` and
`steerAPrevTol`. -/
@[expose] def CarriedConsts.ofLettersSteer (W : LemmaSWindows) (L : StageLetters) (ε εs : ℝ) :
    CarriedConsts :=
  CarriedConsts.ofTols W ε ((L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs) (steerAPrevTol W L εs)

/-- The inner drift of the blend boxes, the letter `L.blendInnerDrift W`. -/
abbrev blendInnerDrift (W : LemmaSWindows) (L : StageLetters) : ℝ := L.blendInnerDrift W

/-- All blend box constants from the letters. -/
@[expose] def BlendBoxConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) (ε εs : ℝ) :
    BlendBoxConsts where
  conf := ConfineConsts.ofLetters W
  carried := CarriedConsts.ofLetters W L ε εs
  phiPrevA := blendScale W
  phiPrevR := Real.exp 1 * L.kF * εs
  phiTopVarpiA := 2 * (W.Cphi + W.Cvth)
  phiTopSA := 2 * W.Cvth
  phiTopLoR := 1 - L.kBlendDrift * εs
  phiTopHiR := 1 + L.kBlendDrift * εs
  vthTopDriftA := 2 * (L.blendInnerDrift W * εs)
  vthTopDriftR := L.blendInnerDrift W * εs
  omPrevA := 2 * (L.kBlendPrev * εs)
  omPrevR := L.kBlendPrev * εs
  rhoTopDriftA := 2 * (L.blendInnerDrift W * εs)
  rhoTopDriftR := L.blendInnerDrift W * εs
  pTopLoA := 1 / 2
  pTopHiA := Real.exp W.GallHi + 1
  pTopLoR := 1
  pTopHiR := Real.exp W.GallHi
  slopeMu := 2 * ε
  rLoR := (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)
  rHiR := (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs)
  psiTolA := 2 * psiTolBase L εs
  psiTolR := psiTolBase L εs

/-- All steer box constants from the letters. -/
@[expose]
def SteerBoxConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) :
    SteerBoxConsts where
  conf := ConfineConsts.ofLetters W
  carried := CarriedConsts.ofLettersSteer W L ε εs
  phiPrevA := 2 * (W.Cphi + W.Cvth)
  phiPrevR := W.Cphi + W.Cvth
  phiTopVarpiA := 2 * (W.Cphi + W.Cvth)
  phiTopSA := 2 * W.Cvth
  phiTopVarpiR := P.cLam * P.H2 * (1 + L.kPhiSteer * εs)
  phiTopSR := 0
  vthTopLoA := 1 / 2
  vthTopHiA := 2 * W.Cvth
  vthTopLoR := 2 / 3 - L.kVarthetaFloor * εs
  vthTopHiR := 1 + L.kVarthetaHi * εs
  omPrevLoA := -(2 * ε)
  omPrevHiA := 2 * W.CWall
  omPrevLoR := -(L.kOmegaPrev * εs)
  omPrevHiR := 1 + P.cLam + L.kOmegaPrev * εs
  lenLoA := 1 / 2
  lenHiA := 2
  lenLoR := 1 - 3 * (L.kChi * εs)
  lenHiR := 3 / 2 + 4 * (L.kChi * εs)
  chiRatLoA := 1 / 2
  chiRatHiA := 2
  chiRatLoR := 1 - L.kChi * εs
  chiRatHiR := 3 / 2 + L.kChi * εs
  chiSharpLoA := 1 - 2 * (L.kChi * εs)
  chiSharpHiA := 3 / 2 + 2 * (L.kChi * εs)
  chiSharpLoR := 1 - L.kChi * εs
  chiSharpHiR := 3 / 2 + L.kChi * εs
  wLoA := -1
  wHiA := 2 + P.cLam
  wLoR := -(L.kOmegaPrev * εs)
  wHiR := 1 + P.cLam + L.kOmegaPrev * εs
  wSharpLoA := -(2 * (L.kOmegaPrev * εs))
  wSharpLoR := -(L.kOmegaPrev * εs)
  pTopLoA := 1 / 4
  pTopHiA := Real.exp (W.GallHi + steerPTopExp W) + 1
  pTopLoR := Real.exp (-1)
  pTopHiR := Real.exp (W.GallHi + steerPTopExp W)
  psiTolA := 2 * psiTolBase L εs
  psiTolR := psiTolBase L εs

/-- The core constants of the boxes, read off the stage letters. -/
@[expose] def CoreConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) : CoreConsts where
  kF := L.kF
  kE1 := L.kE1
  kE23 := L.kE23
  cGomPrevR := 0
  rhoRateS := L.kRhoRate * W.CT
  aRateS := L.kARate * W.CT

/-- Carried constants with positive drift and amplitude tolerances are strict. -/
private theorem carriedStrict_ofTols {W : LemmaSWindows} {ε rho a : ℝ} (hW : W.Valid) (hε : 0 < ε)
    (hrho : 0 < rho) (ha : 0 < a) : CarriedStrict (CarriedConsts.ofTols W ε rho a) where
  vthOldLo := by change W.cvth / 2 < W.cvth; linarith [hW.cvth_pos]
  vthOldHi := by change W.Cvth < 2 * W.Cvth; linarith [hW.Cvth_gt]
  omOldLo := by change W.cW / 2 < W.cW; linarith [hW.cW_pos]
  omOldHi := by change W.CW < 2 * W.CW; linarith [hW.CW_gt, hW.vbar_gt]
  aOld := by change ε < 2 * ε; linarith
  rhoDriftPrev := by change rho < 2 * rho; linarith
  aPrev := by change a < 2 * a; linarith

/-- The blend amplitude tolerance is positive. -/
private theorem blendAPrevTol_pos {W : LemmaSWindows} {L : StageLetters} {εs : ℝ} (hW : W.Valid)
    (hL : L.Valid) (hεs : 0 < εs) : 0 < blendAPrevTol W L εs := by
  have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  unfold blendAPrevTol growthAPrevTol
  have := hL.kClock_pos; have := hL.kRhoIncr_pos; have := hL.kARate_pos
  positivity

/-- The carried bands of the blend are strictly nested. -/
private theorem carriedStrict_ofLetters {W : LemmaSWindows} {L : StageLetters} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hε : 0 < ε) (hεs : 0 < εs) :
    CarriedStrict (CarriedConsts.ofLetters W L ε εs) := by
  have h3 : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have := hL.kRhoIncr_pos; have := hL.kRhoRate_pos
  exact carriedStrict_ofTols hW hε (by positivity) (blendAPrevTol_pos hW hL hεs)

/-- The carried bands of the steer are strictly nested. -/
private theorem carriedStrict_ofLettersSteer {W : LemmaSWindows} {L : StageLetters} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hε : 0 < ε) (hεs : 0 < εs) :
    CarriedStrict (CarriedConsts.ofLettersSteer W L ε εs) := by
  have h3 : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have := hL.kRhoIncr_pos; have := hL.kRhoRate_pos; have := hL.kARate_pos
  have hb := blendAPrevTol_pos hW hL hεs
  have he : 1 ≤ Real.exp (L.kARate * W.CT * εs) := Real.one_le_exp (by positivity)
  refine carriedStrict_ofTols hW hε (by positivity) ?_
  unfold steerAPrevTol; nlinarith

/-- The blend bands built from the letters are strictly nested, under the ranges of the letters and
`SmallEnough`. -/
theorem blendStrict_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hPW : P.Compatible W)
    (hP : P.Admissible) (hε : 0 < ε)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    BlendStrict (BlendBoxConsts.ofLetters W L ε εs) where
  carried := carriedStrict_ofLetters hW hL hε hεs
  phiPrev := by
    change Real.exp 1 * L.kF * εs < blendScale W
    have hdom := hsmall.blend_strict
    have h3 : 3 * Real.exp 1 * L.kF ≤ L.kBlendPrev := hDom.kBlendPrev_dom
    have hF : 0 < Real.exp 1 * L.kF * εs := by
      have := hL.kF_pos; have := Real.exp_pos 1; positivity
    nlinarith
  phiTopVarpiA_nonneg := by
    change 0 ≤ 2 * (W.Cphi + W.Cvth)
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  phiTopLo := by
    change -(2 * W.Cvth) < 1 - L.kBlendDrift * εs
    have h := hsmall.blend_chi1
    have h2 : 0 ≤ L.kGrowthDrift * εs := (mul_pos hL.kGrowthDrift_pos hεs).le
    nlinarith [hW.Cvth_gt]
  phiTopHi := by
    change 1 + L.kBlendDrift * εs < 2 * W.Cvth
    have h := hsmall.blend_chi1
    have h2 : 0 ≤ L.kGrowthDrift * εs := (mul_pos hL.kGrowthDrift_pos hεs).le
    nlinarith [hW.Cvth_gt]
  vthTopDrift := by
    change L.blendInnerDrift W * εs < 2 * (L.blendInnerDrift W * εs)
    have hI : 0 < L.blendInnerDrift W * εs := mul_pos (StageLetters.blendInnerDrift_pos hW hL) hεs
    linarith
  omPrev := by
    change L.kBlendPrev * εs < 2 * (L.kBlendPrev * εs)
    linarith [mul_pos hL.kBlendPrev_pos hεs]
  rhoTopDrift := by
    change L.blendInnerDrift W * εs < 2 * (L.blendInnerDrift W * εs)
    have hI : 0 < L.blendInnerDrift W * εs := mul_pos (StageLetters.blendInnerDrift_pos hW hL) hεs
    linarith
  pTopLo := by change (1 : ℝ) / 2 < 1; norm_num
  pTopHi := by change Real.exp W.GallHi < Real.exp W.GallHi + 1; linarith
  slopeLo := by
    change 1 - 2 * ε < (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)
    exact hsmall.slope_lo
  slopeHi := by
    change (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) < 1 + 2 * ε
    exact hsmall.slope_hi
  slopeMu_pos := by change 0 < 2 * ε; linarith
  aPrevTolR_le_one := by
    change blendAPrevTol W L εs ≤ 1
    have h1 : blendAPrevTol W L εs ≤ L.kEpsA * εs := by
      unfold blendAPrevTol growthAPrevTol
      have hx0 : 0 ≤ L.kARate * W.CT * εs := by
        have := hL.kARate_pos
        have hCT' : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
        positivity
      have hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA := by
        have := hDom.kEpsA_dom2; linarith
      nlinarith [mul_le_mul_of_nonneg_right hLad hεs.le]
    linarith [hsmall.epsA_one]
  psiTol := by
    change psiTolBase L εs < 2 * psiTolBase L εs
    have : 0 < psiTolBase L εs := by
      unfold psiTolBase
      have := hL.kPsi_pos; have := hL.kPsiG_pos; positivity
    linarith

/-- The steer bands built from the letters are strictly nested, under the ranges of the letters,
`ε ≤ 1/4` and `SmallEnough`. -/
theorem steerStrict_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hPW : P.Compatible W)
    (hP : P.Admissible) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    SteerStrict (SteerBoxConsts.ofLetters W L P ε εs) where
  carried := carriedStrict_ofLettersSteer hW hL hε hεs
  phiPrev := by
    change W.Cphi + W.Cvth < 2 * (W.Cphi + W.Cvth)
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  phiTopVarpi := by
    change P.cLam * P.H2 * (1 + L.kPhiSteer * εs) ≤ 2 * (W.Cphi + W.Cvth)
    have h := hsmall.phi_window
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  phiTopS := by change (0 : ℝ) < 2 * W.Cvth; linarith [hW.Cvth_gt]
  vthTopLo := by
    change (1 : ℝ) / 2 < 2 / 3 - L.kVarthetaFloor * εs
    have h := hsmall.varthetaFloor_sixth
    linarith
  vthTopHi := by
    change 1 + L.kVarthetaHi * εs < 2 * W.Cvth
    have h := hsmall.vartheta_eps
    have h2 : L.kVarthetaHi * εs ≤ max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans' (le_max_right _ _)) hεs.le
    linarith [hW.Cvth_gt]
  omPrevLo := by
    change -(2 * ε) < -(L.kOmegaPrev * εs)
    linarith [hsmall.omPrev_eps]
  omPrevHi := by
    change 1 + P.cLam + L.kOmegaPrev * εs < 2 * W.CWall
    linarith [hsmall.omegaAll_window, hPW.CWall_gt, hP.cLam_pos]
  lenLo := by
    change (1 : ℝ) / 2 < 1 - 3 * (L.kChi * εs)
    have h := hsmall.chi_16th
    linarith
  lenHi := by
    change 3 / 2 + 4 * (L.kChi * εs) < (2 : ℝ)
    have h := hsmall.chi_16th
    linarith
  chiRatLo := by change (1 : ℝ) / 2 < 1 - L.kChi * εs; linarith [hsmall.chi_eps]
  chiRatHi := by change 3 / 2 + L.kChi * εs < (2 : ℝ); linarith [hsmall.chi_eps]
  chiSharpLo := by
    change 1 - 2 * (L.kChi * εs) < 1 - L.kChi * εs
    linarith [mul_pos hL.kChi_pos hεs]
  chiSharpHi := by
    change 3 / 2 + L.kChi * εs < 3 / 2 + 2 * (L.kChi * εs)
    linarith [mul_pos hL.kChi_pos hεs]
  wLo := by change (-1 : ℝ) < -(L.kOmegaPrev * εs); linarith [hsmall.omPrev_eps]
  wHi := by
    change 1 + P.cLam + L.kOmegaPrev * εs < 2 + P.cLam
    linarith [hsmall.omPrev_eps]
  wSharpLo := by
    change -(2 * (L.kOmegaPrev * εs)) < -(L.kOmegaPrev * εs)
    linarith [mul_pos hL.kOmegaPrev_pos hεs]
  pTopLo := by
    change (1 : ℝ) / 4 < Real.exp (-1)
    have h4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) h4
  pTopHi := by
    change Real.exp (W.GallHi + steerPTopExp W) < Real.exp (W.GallHi + steerPTopExp W) + 1
    linarith
  chiSharpLoA_pos := by
    change (0 : ℝ) < 1 - 2 * (L.kChi * εs)
    linarith [hsmall.chi_eps]
  aPrevTolA_lt_one := by
    change 2 * ((1 + blendAPrevTol W L εs) * Real.exp (L.kARate * W.CT * εs) - 1) < 1
    have hs := hsmall.aPrevTol_small
    have hbE : blendAPrevTol W L εs ≤ L.kEpsA * εs := by
      unfold blendAPrevTol growthAPrevTol
      have hx0 : 0 ≤ L.kARate * W.CT * εs := by
        have := hL.kARate_pos
        have hCT' : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
        positivity
      have hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA := by
        have := hDom.kEpsA_dom2; linarith
      nlinarith [mul_le_mul_of_nonneg_right hLad hεs.le]
    have hb0 := blendAPrevTol_pos hW hL hεs
    suffices hE : 2 * ((1 + L.kEpsA * εs) * Real.exp (L.kARate * W.CT * εs) - 1) < 1 by nlinarith
    have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
    have hx : 0 < L.kARate * W.CT * εs := by have := hL.kARate_pos; positivity
    have hexp : Real.exp (L.kARate * W.CT * εs) ≤
        1 + L.kARate * W.CT * εs + (L.kARate * W.CT * εs) ^ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := L.kARate * W.CT * εs)
        (by rw [abs_of_pos hx]; linarith)
      have h' := (abs_le.mp h).2
      linarith
    nlinarith
  psiTol := by
    change psiTolBase L εs < 2 * psiTolBase L εs
    have : 0 < psiTolBase L εs := by
      unfold psiTolBase
      have := hL.kPsi_pos; have := hL.kPsiG_pos; positivity
    linarith

/-- The confinement constants lie inside the thresholds of the stage field when `detLo < 1`,
`lenLo < 1/2` and `z2Lo < 1/4`. -/
theorem confineInside_ofLetters {W : LemmaSWindows} {th : StageField.Thresholds}
    (hdet : th.detLo < 1) (hlen : th.lenLo < 1 / 2) (hz2 : th.z2Lo < 1 / 4) :
    ConfineInside th (ConfineConsts.ofLetters W) where
  det := hdet
  len := hlen
  z2 := hz2

/-- The frame factor is at least 2 for valid windows. -/
private theorem two_le_frameFactor {W : LemmaSWindows} (hW : W.Valid) : 2 ≤ frameFactor W := by
  unfold frameFactor confLenHi confLenLo
  have hCW : 0 ≤ max W.CW W.CWall := le_max_of_le_left (by linarith [hW.CW_gt, hW.vbar_gt])
  nlinarith

/-- The frame constant is at least `CK`, `CK exp(normCapG)` and `exp(normCapG) s*`. -/
theorem frameKOf_ge {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) :
    W.CK ≤ frameKOf W ∧ W.CK * Real.exp (normCapG W) ≤ frameKOf W ∧
      Real.exp (normCapG W) * P.sStar ≤ frameKOf W := by
  have hF := two_le_frameFactor hW
  have hlo : 0 < W.zetaLo := hW.zeta2Lo_pos.trans hW.zeta2Lo_lt_zetaLo
  have hhi : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
  have hCK3 : 3 ≤ W.CK := by
    unfold LemmaSWindows.CK
    rw [le_div_iff₀ (by positivity)]
    have h1 : W.zetaLo ^ 2 ≤ 1 := by nlinarith [hW.zetaLo_lt_one]
    nlinarith [hW.zetaHi_gt]
  have hCbar : 0 ≤ max W.CW W.CWall := le_max_of_le_left (by linarith [hW.CW_gt, hW.vbar_gt])
  have hMom : 0 ≤ max (5 / 2 + W.cv) (2 * W.CWall) :=
    le_max_of_le_right (by linarith [hPW.CWall_gt, hP.cLam_pos])
  have hCS : 0 < W.CS := by linarith [hW.CS_gt]
  have hE : 1 ≤ Real.exp (normCapG W) := by
    apply Real.one_le_exp; unfold normCapG
    have hCW0 : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    positivity
  have hs : P.sStar ≤ 1 / 8 := hPW.sStar_le
  have hs0 : 0 < P.sStar := hP.sStar_pos
  have hT2 : 0 ≤ W.CK * (2 * ((2 : ℝ) / (1 / 2)) + 8 / 3 * ((2 : ℝ) / (1 / 2)) ^ 3 *
      max W.CW W.CWall * W.CS) * (2 * ((2 : ℝ) / (1 / 2)) + 4 * ((2 : ℝ) / (1 / 2)) ^ 3 *
      max W.CW W.CWall) ^ 2 := by positivity
  have hT3 : 0 ≤ 17 / 16 * (2 * ((2 : ℝ) / (1 / 2)) + 2 * ((2 : ℝ) / (1 / 2)) ^ 3 *
      (4 / 3 * max W.CW W.CWall * W.CS + 4 * max W.CW W.CWall) +
      2 * ((2 : ℝ) / (1 / 2)) ^ 3 * (1 / 16 + max (5 / 2 + W.cv) (2 * W.CWall) * (5 / 8))) := by
    positivity
  have hT1 : W.CK * Real.exp (normCapG W) * 4 ≤
      (W.CK * Real.exp (normCapG W) + 3 + 8 * W.CW * W.CS) * frameFactor W ^ 2 := by
    have h4 : 4 ≤ frameFactor W ^ 2 := by nlinarith
    have hA : 0 ≤ W.CK * Real.exp (normCapG W) := by positivity
    have hB :
        W.CK * Real.exp (normCapG W) ≤ W.CK * Real.exp (normCapG W) + 3 + 8 * W.CW * W.CS := by
      have := hW.CW_gt; have := hW.vbar_gt; nlinarith
    nlinarith
  have hmain : W.CK * Real.exp (normCapG W) * 4 ≤ frameKOf W := by
    unfold frameKOf confLenHi confLenLo; linarith
  have hCKE : W.CK ≤ W.CK * Real.exp (normCapG W) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith

end BoxesGeneric

namespace BoxesGrowth

/-- All growth box constants from the letters, among them the covector length band `[1/2, 2]`
recovered in `[1 - kGrowthDrift εs, 1 + 2 kGrowthDrift εs]`. -/
@[expose]
def Consts.ofLetters (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) :
    Consts where
  phiPrevA := 2 * (W.Cphi + W.Cvth)
  phiPrevR := 0
  phiTopA1 := 2 * (W.Cphi + W.Cvth)
  phiTopA2 := 2 * W.Cvth
  phiTopR1 := 0
  phiTopR2 := 1
  vthTopLoA := 0
  vthTopLoR := 1 - L.kGrowthDrift * εs
  vthTopHiR := 1
  vthTopHiA := 2 * W.Cvth
  OmPrevLoA := 2 * ε
  OmPrevLoR := 0
  OmPrevHiR := 0
  OmPrevHiA := 2 * W.CWall
  chiLoA := 1 / 2
  chiLoR := 1 - L.kGrowthDrift * εs
  chiHiR := 1 + 2 * (L.kGrowthDrift * εs)
  chiHiA := 2
  rhoDriftLoA := -(2 * L.kRhoIncr)
  rhoDriftLoR := 0
  rhoDriftHiR := L.kRhoIncr
  rhoDriftHiA := 2 * L.kRhoIncr
  OmOldLoA := W.cW / 2
  OmOldLoR := W.cW
  OmOldHiR := W.CW
  OmOldHiA := 2 * W.CW
  aOldA := 2 * (L.kAmpHold * εs)
  aOldR := L.kAmpHold * εs
  vthOldLoA := W.cvth / 2
  vthOldLoR := W.cvth
  vthOldHiR := W.Cvth
  vthOldHiA := 2 * W.Cvth
  aPrevA := 2 * BoxesGeneric.growthAPrevTol L εs
  aPrevR := BoxesGeneric.growthAPrevTol L εs
  slopeMu := 2 * ε
  rLoR := (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)
  rHiR := (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs)
  psiTolA := 2 * BoxesGeneric.psiTolBase L εs
  psiTolR := BoxesGeneric.psiTolBase L εs
  psiCap := P.psiPlus
  lenLoC := 1 / 2
  lenHiC := 2
  z2C := 1 / 4

/-- The cap constants of growth, built from `exp(normCapG)` and `CK`. -/
@[expose] def CapConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) (εs : ℝ) : CapConsts where
  normCapOne := Real.exp (BoxesGeneric.normCapG W)
  normCapCoef := W.CK * Real.exp (BoxesGeneric.normCapG W)
  ThetaOldCoef := 2
  ThetaTopCoef := 27 * (1 + W.Cvth)
  OmOldCoef := 2 * W.CW
  OmTopCoef := 3
  taMaxCoef := 1 + L.kTau * εs

/-- The growth box constants and cap constants from the letters, as one record. -/
@[expose]
def GrowthBoxConsts.ofLetters (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) :
    GrowthBoxConsts where
  box := Consts.ofLetters W L P ε εs
  cap := CapConsts.ofLetters W L εs

/-- The growth bands built from the letters are strictly nested, under the ranges and `SmallEnough`.
-/
theorem Consts.ofLetters_strict {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hPW : P.Compatible W) (hP : P.Admissible) (hε : 0 < ε)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    (Consts.ofLetters W L P ε εs).Strict where
  phiPrev := by
    change (0 : ℝ) < 2 * (W.Cphi + W.Cvth)
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  phiTop1 := by
    change (0 : ℝ) ≤ 2 * (W.Cphi + W.Cvth)
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  phiTop2 := by change (1 : ℝ) < 2 * W.Cvth; linarith [hW.Cvth_gt]
  phiTopR1_nonneg := by
    change (0 : ℝ) ≤ 2 * (W.Cphi + W.Cvth) - 0
    have h1 : 0 < W.Cphi := lt_of_le_of_lt (by
      have := hP.one_le_H2; have := hP.cLam_pos; positivity) hPW.Cphi_gt
    linarith [hW.Cvth_gt]
  vthTopLo := by
    change (0 : ℝ) < 1 - L.kGrowthDrift * εs
    have h := hsmall.blend_chi1
    have h2 : 0 ≤ L.kBlendDrift * εs := (mul_pos hL.kBlendDrift_pos hεs).le
    nlinarith
  vthTopHi := by change (1 : ℝ) < 2 * W.Cvth; linarith [hW.Cvth_gt]
  OmPrevLo := by change (0 : ℝ) < 2 * ε; linarith
  OmPrevHi := by
    change (0 : ℝ) < 2 * W.CWall
    linarith [hPW.CWall_gt, hP.cLam_pos]
  chiLo := by
    change (1 : ℝ) / 2 < 1 - L.kGrowthDrift * εs
    have h := hsmall.growthDrift_half
    linarith
  chiHi := by
    change 1 + 2 * (L.kGrowthDrift * εs) < (2 : ℝ)
    have h := hsmall.growthDrift_half
    linarith
  rhoDriftLo := by
    change -(2 * L.kRhoIncr) < 0
    linarith [hL.kRhoIncr_pos]
  rhoDriftHi := by
    change L.kRhoIncr < 2 * L.kRhoIncr
    linarith [hL.kRhoIncr_pos]
  OmOldLo := by change W.cW / 2 < W.cW; linarith [hW.cW_pos]
  OmOldHi := by change W.CW < 2 * W.CW; linarith [hW.CW_gt, hW.vbar_gt]
  aOld := by
    change L.kAmpHold * εs < 2 * (L.kAmpHold * εs)
    linarith [mul_pos hL.kAmpHold_pos hεs]
  vthOldLo := by change W.cvth / 2 < W.cvth; linarith [hW.cvth_pos]
  vthOldHi := by change W.Cvth < 2 * W.Cvth; linarith [hW.Cvth_gt]
  aPrev := by
    change BoxesGeneric.growthAPrevTol L εs < 2 * BoxesGeneric.growthAPrevTol L εs
    have : 0 < BoxesGeneric.growthAPrevTol L εs := by
      unfold BoxesGeneric.growthAPrevTol
      have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
    linarith
  slopeMu_pos := by change 0 < 2 * ε; linarith
  rLo := by
    change 1 - 2 * ε < (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)
    exact hsmall.slope_lo
  rHi := by
    change (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) < 1 + 2 * ε
    exact hsmall.slope_hi
  psiTol := by
    change BoxesGeneric.psiTolBase L εs < 2 * BoxesGeneric.psiTolBase L εs
    have : 0 < BoxesGeneric.psiTolBase L εs := by
      unfold BoxesGeneric.psiTolBase
      have := hL.kPsi_pos; have := hL.kPsiG_pos; positivity
    linarith

end BoxesGrowth

/-- `63/100 < 2/π`. -/
private theorem two_div_pi_gt : (63 / 100 : ℝ) < 2 / Real.pi := by cega

/-- The integrand `((1 + τ²/2)² (1 + τ))⁻¹` of `I0` is continuous on `[0, 1]`. -/
private theorem I0_integrand_continuousOn :
    ContinuousOn (fun τ : ℝ ↦ ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹) (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le (zero_le_one' ℝ)]
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ ?_ ?_
    · exact (by fun_prop : Continuous fun τ : ℝ ↦ (1 + τ ^ 2 / 2) ^ 2).continuousOn
    · intro x _; positivity
  · refine ContinuousOn.inv₀ ?_ ?_
    · exact (by fun_prop : Continuous fun τ : ℝ ↦ 1 + τ).continuousOn
    · intro x hx
      have : 0 ≤ x := hx.1
      exact ne_of_gt (by linarith)

/-- The integral `I0` is at most 1. -/
theorem I0_le_one : I0 ≤ 1 := by
  unfold I0
  have hint := I0_integrand_continuousOn.intervalIntegrable (μ := MeasureTheory.volume)
  have hle :
      ∫ τ in (0 : ℝ)..1, ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const ?_
    intro τ hτ
    obtain ⟨h0, _⟩ := hτ
    have hA : 1 ≤ (1 + τ ^ 2 / 2) ^ 2 := by nlinarith
    have hB : 1 ≤ 1 + τ := by linarith
    have hA' : ((1 + τ ^ 2 / 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
    have hB' : (1 + τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    have hB0 : 0 ≤ (1 + τ)⁻¹ := by positivity
    calc ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹ ≤ 1 * 1 := mul_le_mul hA' hB' hB0 zero_le_one
      _ = 1 := by ring
  simpa using hle

/-- The steer constants satisfy `εs (3 + 2 aOldTolA) < (1 - aPrevTolA) vthTopLoA (2/π)`, the
condition that keeps the top amplitude of the steer away from zero. -/
theorem hlet_steer_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    εs * (3 + 2 * (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs).carried.aOldTolA) <
      (1 - (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs).carried.aPrevTolA) *
        (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs).vthTopLoA * (2 / Real.pi) := by
  change εs * (3 + 2 * (2 * ε)) <
    (1 - 2 * BoxesGeneric.steerAPrevTol W L εs) * (1 / 2) * (2 / Real.pi)
  have ha := BoxesGeneric.steerAPrevTol_le (P := P) hW hL hDom hεs hsmall
  have hq := hsmall.epsA_quarter
  have h28 := hsmall.eps_28th
  have hpi := two_div_pi_gt
  have hL1 : εs * (3 + 2 * (2 * ε)) ≤ 4 * εs := by nlinarith
  have hR : (1 / 2 : ℝ) * (1 / 2) * (63 / 100) ≤
      (1 - 2 * BoxesGeneric.steerAPrevTol W L εs) * (1 / 2) * (2 / Real.pi) := by nlinarith
  nlinarith

/-- The blend and growth constants satisfy the cap inequality for the top amplitude during the
blend. -/
theorem rb_cap_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    ((1 + (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).carried.aPrevTolA) *
          ((BoxesGrowth.Consts.ofLetters W L P ε εs).vthTopHiR +
            (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).vthTopDriftA) +
        εs * (3 + 2 * (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).carried.aOldTolA)) *
      (1 + (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).slopeMu) * (1 + L.kGyr * εs) ≤
      (1 - εs) * (BoxesGrowth.Consts.ofLetters W L P ε εs).chiLoR *
        Real.exp (-(BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).rhoTopDriftA) *
        Real.log (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).pTopHiR := by
  change ((1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (1 + 2 * (L.blendInnerDrift W * εs)) +
        εs * (3 + 2 * (2 * ε))) * (1 + 2 * ε) * (1 + L.kGyr * εs) ≤
      (1 - εs) * (1 - L.kGrowthDrift * εs) * Real.exp (-(2 * (L.blendInnerDrift W * εs))) *
        Real.log (Real.exp W.GallHi)
  rw [Real.log_exp]
  have hS := hsmall.rbcap_small
  have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have hb : BoxesGeneric.blendAPrevTol W L εs ≤ L.kEpsA * εs := by
    unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA := by
      have := hDom.kEpsA_dom2; linarith
    have h0 : 0 ≤ L.kARate * W.CT * εs := by have := hL.kARate_pos; positivity
    have h1 := mul_le_mul_of_nonneg_right hLad hεs.le
    linarith
  have hb0 : 0 ≤ BoxesGeneric.blendAPrevTol W L εs := by
    unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; have := hL.kARate_pos; positivity
  have hbid0 : 0 ≤ L.blendInnerDrift W * εs :=
    mul_nonneg (StageLetters.blendInnerDrift_nonneg hW hL) hεs.le
  have hG0 : 0 ≤ L.kGyr * εs := (mul_pos hL.kGyr_pos hεs).le
  have hD0 : 0 ≤ L.kGrowthDrift * εs := (mul_pos hL.kGrowthDrift_pos hεs).le
  set S : ℝ := (2 * L.kEpsA + 2 * L.blendInnerDrift W + L.kGyr + L.kGrowthDrift + 4) * εs
  have hS0 : 0 ≤ S := by linarith
  have hA : (1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (1 + 2 * (L.blendInnerDrift W * εs)) ≤
      (1 + S) * (1 + S) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hB : εs * (3 + 2 * (2 * ε)) ≤ S := by nlinarith
  have hC : ((1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (1 + 2 * (L.blendInnerDrift W * εs)) +
      εs * (3 + 2 * (2 * ε))) ≤ (1 + S) * (1 + S) + S := by linarith
  have hLHS : ((1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (1 + 2 * (L.blendInnerDrift W * εs)) +
        εs * (3 + 2 * (2 * ε))) * (1 + 2 * ε) * (1 + L.kGyr * εs) ≤
      ((1 + S) * (1 + S) + S) * (3 / 2) * (1 + S) := by
    apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) (by positivity)) (by linarith)
      (by positivity) (by positivity)
  have hLnum : ((1 + S) * (1 + S) + S) * (3 / 2) * (1 + S) ≤ 2 := by
    have a1 : (1 + S) * (1 + S) ≤ (21 / 20) * (21 / 20) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have a2 : ((1 + S) * (1 + S) + S) * (3 / 2) ≤ (461 / 400) * (3 / 2) := by linarith
    have a3 : ((1 + S) * (1 + S) + S) * (3 / 2) * (1 + S) ≤ (461 / 400) * (3 / 2) * (21 / 20) :=
      mul_le_mul a2 (by linarith) (by linarith) (by norm_num)
    linarith
  have hG : 5 / 2 ≤ W.GallHi := by linarith [hW.Ghi_gt, hW.GallHi_ge, hW.vbar_gt]
  have hexp : 1 - S ≤ Real.exp (-(2 * (L.blendInnerDrift W * εs))) := by
    have := Real.add_one_le_exp (-(2 * (L.blendInnerDrift W * εs)))
    linarith
  have hN1 : 0 ≤ 1 - εs := by linarith
  have hN2 : 0 ≤ 1 - L.kGrowthDrift * εs := by linarith
  have hR1 : (1 - S / 4) * (1 - S) * (1 - S) ≤
      (1 - εs) * (1 - L.kGrowthDrift * εs) * Real.exp (-(2 * (L.blendInnerDrift W * εs))) := by
    apply mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) hN1) hexp
      (by linarith) (mul_nonneg hN1 hN2)
  have hRnum : (21 : ℝ) / 25 ≤ (1 - S / 4) * (1 - S) * (1 - S) := by
    have b1 : (79 : ℝ) / 80 * (19 / 20) ≤ (1 - S / 4) * (1 - S) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have b2 : (79 : ℝ) / 80 * (19 / 20) * (19 / 20) ≤ (1 - S / 4) * (1 - S) * (1 - S) :=
      mul_le_mul b1 (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
    linarith
  have hR0 : 0 ≤ (1 - εs) * (1 - L.kGrowthDrift * εs) *
      Real.exp (-(2 * (L.blendInnerDrift W * εs))) := by positivity
  have hfin : (21 : ℝ) / 25 * (5 / 2) ≤ (1 - εs) * (1 - L.kGrowthDrift * εs) *
      Real.exp (-(2 * (L.blendInnerDrift W * εs))) * W.GallHi :=
    mul_le_mul (le_trans hRnum hR1) hG (by norm_num) hR0
  linarith

end StageAux
end Skeleton
end AffineCore
