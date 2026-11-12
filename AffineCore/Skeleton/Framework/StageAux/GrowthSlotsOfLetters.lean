/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.LemmaS.Hypothesis
public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
public import AffineCore.Skeleton.Leaves.ConstsOfLetters
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The letter-side halves of the fact bundles

We prove the letter-side bundles for the constants chosen from the letters, from the letter ranges,
`Dominates` and `SmallEnough`: the cap facts `CapFacts`, `Adequate`, `SteerPampFactsA`, `HitsGapA`,
`GrowthFactsA`, `InitBSFactsA` (through the room `InitBSRoom`) and `SteerDataFactsA` (through the
deviation room `DevRoom`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthSlotsOfLetters

open LemmaS BoxesGrowth GrowthAdequate

/-- Facts about the cap coefficients: `taMaxCoef > 0`, the old vorticity cap above the assumed
edges, `ThetaOldCoef ≥ 1`, `normCapOne ≥ 1` and `normCapCoef ≥ CK`. -/
structure CapFacts (W : LemmaSWindows) (cap : CapConsts) : Prop where
  /-- The coefficient of the allowed growth time is positive. -/
  taMaxCoef_pos : 0 < cap.taMaxCoef
  /-- The vorticity cap contains both endpoints of the older-layer window. -/
  omOld_le_cap : max |W.cW / 2| |2 * W.CW| ≤ cap.OmOldCoef
  /-- The older-layer amplitude cap has a coefficient at least one. -/
  thetaOld_one_le : 1 ≤ cap.ThetaOldCoef
  /-- The first-layer flow-map cap is at least one. -/
  normCapOne_one_le : 1 ≤ cap.normCapOne
  /-- The later-layer flow-map cap coefficient dominates the window bound. -/
  normCapCoef_CK_le : W.CK ≤ cap.normCapCoef

/-- The cap coefficients chosen from the letters satisfy `CapFacts`. -/
private theorem capFacts_ofLetters {W : LemmaSWindows} {L : StageLetters} {εs : ℝ} (hW : W.Valid)
    (hL : L.Valid) (hεs : 0 < εs) : CapFacts W (CapConsts.ofLetters W L εs) where
  taMaxCoef_pos := by
    change 0 < 1 + L.kTau * εs; have := mul_pos hL.kTau_pos hεs; linarith
  omOld_le_cap := by
    change max |W.cW / 2| |2 * W.CW| ≤ 2 * W.CW
    have h1 := hW.cW_pos; have h2 := hW.cW_lt
    have h3 : 1 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact max_le (by linarith) le_rfl
  thetaOld_one_le := by show (1 : ℝ) ≤ _; unfold CapConsts.ofLetters; norm_num
  normCapOne_one_le := by
    change (1 : ℝ) ≤ Real.exp (BoxesGeneric.normCapG W)
    refine Real.one_le_exp ?_
    unfold BoxesGeneric.normCapG
    have : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have : 0 < W.CS := by linarith [hW.CS_gt]
    have : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
    positivity
  normCapCoef_CK_le := by
    change W.CK ≤ W.CK * Real.exp (BoxesGeneric.normCapG W)
    have hCK : 0 ≤ W.CK := by
      unfold LemmaSWindows.CK; have := hW.zetaLo_pos; have := hW.zetaHi_gt; positivity
    have h1 : (1 : ℝ) ≤ Real.exp (BoxesGeneric.normCapG W) := by
      refine Real.one_le_exp ?_
      unfold BoxesGeneric.normCapG
      have : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
      have : 0 < W.CS := by linarith [hW.CS_gt]
      have : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
      positivity
    nlinarith

/-- Under `Dominates` and `SmallEnough`, `4 steerAPrevTol ≤ 1`. -/
private theorem four_steerAPrevTol_le_one {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) : 4 * BoxesGeneric.steerAPrevTol W L εs ≤ 1 := by
  have h := BoxesGeneric.steerAPrevTol_le (ε := ε) hW hL hDom hεs hsmall
  have := hsmall.epsA_quarter
  linarith

/-- The deviations `kLogCoef εs` and `kEigen εs` are positive and their combination is below
`1/2`. -/
private theorem slope_devs {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) :
    0 < L.kLogCoef * εs ∧ 0 < L.kEigen * εs ∧
      L.kLogCoef * εs + L.kEigen * εs + L.kLogCoef * εs * (L.kEigen * εs) < 1 / 2 := by
  have ha : 0 < L.kLogCoef * εs := mul_pos hL.kLogCoef_pos hεs
  have hb : 0 < L.kEigen * εs := mul_pos hL.kEigen_pos hεs
  have h := hsmall.slope_hi
  have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
  refine ⟨ha, hb, ?_⟩
  nlinarith

/-- `(1 - kLogCoef εs)(1 - kEigen εs) ≤ 1 ≤ (1 + kLogCoef εs)(1 + kEigen εs)` and the related
bounds. -/
private theorem slopeRatio_window {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hL : L.Valid) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) :
    0 < (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs) ∧
      (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs) ≤ 1 ∧
      1 ≤ (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) := by
  obtain ⟨ha, hb, hs⟩ := slope_devs hL hεle hεs hsmall
  refine ⟨mul_pos (by nlinarith) (by nlinarith), by nlinarith, by nlinarith⟩

/-- The tolerances of the previous gradient ratio increase from growth to blend to steer, and the
steer tolerance is at most `1/4`. -/
private theorem aPrevTol_ladder {W : LemmaSWindows} {L : StageLetters} {εs : ℝ} (hW : W.Valid)
    (hL : L.Valid) (hεs : 0 < εs) (hAPrev : 4 * BoxesGeneric.steerAPrevTol W L εs ≤ 1) :
    0 ≤ BoxesGeneric.growthAPrevTol L εs ∧
      BoxesGeneric.growthAPrevTol L εs ≤ BoxesGeneric.blendAPrevTol W L εs ∧
      BoxesGeneric.blendAPrevTol W L εs < BoxesGeneric.steerAPrevTol W L εs ∧
      BoxesGeneric.steerAPrevTol W L εs ≤ 1 / 4 := by
  have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have hx : 0 < L.kARate * W.CT * εs := mul_pos (mul_pos hL.kARate_pos hCT) hεs
  have hg : 0 ≤ BoxesGeneric.growthAPrevTol L εs := by
    unfold BoxesGeneric.growthAPrevTol
    have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hgb : BoxesGeneric.growthAPrevTol L εs ≤ BoxesGeneric.blendAPrevTol W L εs := by
    unfold BoxesGeneric.blendAPrevTol; linarith
  have hbs : BoxesGeneric.blendAPrevTol W L εs < BoxesGeneric.steerAPrevTol W L εs := by
    unfold BoxesGeneric.steerAPrevTol
    have h1 : 1 < Real.exp (L.kARate * W.CT * εs) := Real.one_lt_exp_iff.mpr hx
    nlinarith
  exact ⟨hg, hgb, hbs, by linarith⟩

/-- The growth constants chosen from the letters are `Adequate`. -/
theorem adequate_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hε : 0 < ε)
    (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) :
    Adequate (GrowthBoxConsts.ofLetters W L P ε εs) W (HypConsts.ofLetters W L P εs) := by
  have hcap := capFacts_ofLetters hW hL hεs
  obtain ⟨_, hrlo, hrhi⟩ := slopeRatio_window hL hεle hεs hsmall
  have hGD : 0 < L.kGrowthDrift * εs := mul_pos hL.kGrowthDrift_pos hεs
  have hBD : 0 < L.kBlendDrift * εs := mul_pos hL.kBlendDrift_pos hεs
  have hchi := hsmall.blend_chi1
  exact
  { strict := Consts.ofLetters_strict hW hL hPW hP hε hεs hsmall
    z2C_eighth := by change (1 / 8 : ℝ) ≤ 1 / 4; norm_num
    taMaxCoef_pos := hcap.taMaxCoef_pos
    phiPrevR_zero := rfl
    OmPrevLoR_zero := rfl
    OmPrevHiR_zero := rfl
    vthTopLoR_nonneg := by change (0 : ℝ) ≤ 1 - L.kGrowthDrift * εs; nlinarith
    b1_aTolLand_le_one := by change L.kClock * εs ≤ 1; exact hsmall.clock_small
    slopeRatio_planting := ⟨hrlo, hrhi⟩
    b1_vthOldLo_nonneg := by change (0 : ℝ) ≤ W.cvth / 2; linarith [hW.cvth_pos]
    b1_vthOldHi_nonneg := by change (0 : ℝ) ≤ 2 * W.Cvth; linarith [hW.Cvth_gt]
    b1_vthTopLoA_nonneg := le_rfl
    b1_vthTopHiR_one_le := le_rfl
    b1_vthTopLoR_le_one := by change 1 - L.kGrowthDrift * εs ≤ (1 : ℝ); linarith
    b1_phiTopR1_nonneg := le_rfl
    b1_phiTopR2_one_le := le_rfl
    b1_OmOldLoA_nonneg := by change (0 : ℝ) ≤ W.cW / 2; linarith [hW.cW_pos]
    b1_omOld_le_cap := hcap.omOld_le_cap
    b1_thetaOld_one_le := hcap.thetaOld_one_le
    b1_top_lenLo := le_rfl
    b1_top_lenHi := le_rfl
    b1c_psiTol_le_one := by
      change 2 * ((L.kPsi + L.kPsiG * εs) * εs) ≤ 1
      exact hsmall.psi_window3.2
    b1c_CK_nonneg := by
      change 0 ≤ W.CK
      unfold LemmaSWindows.CK
      have := hW.zetaLo_pos; have := hW.zetaHi_gt; positivity
    b1c_aOldA_nonneg := by
      change 0 ≤ 2 * (L.kAmpHold * εs); have := mul_pos hL.kAmpHold_pos hεs; linarith
    b1c_aOldA_lt_one := by
      change 2 * (L.kAmpHold * εs) < 1
      have := hsmall.ampHold_eps
      have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
      linarith
    b1c_chiLoA_pos := by change (0 : ℝ) < 1 / 2; norm_num
    b1c_aPrevA_nonneg := by
      change 0 ≤ 2 * BoxesGeneric.growthAPrevTol L εs
      have : 0 ≤ BoxesGeneric.growthAPrevTol L εs := by
        unfold BoxesGeneric.growthAPrevTol
        have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
      linarith
    b1c_slopeMu_lt_one := by
      change 2 * ε < 1
      have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
      linarith
    b1_lenLo_pos := by
      change (0 : ℝ) < 1 - L.kZetaLen * εs
      linarith [hsmall.zetaLen_window.1, hW.zetaLo_pos] }

/-- `SteerPampFactsA` for the constants chosen from the letters. -/
theorem steerPampA_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) (hDom : L.Dominates W P) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) (δ : ℝ) :
    SteerPampFactsA W P N1 k (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) j δ := by
  obtain ⟨hpos, _, _⟩ := slopeRatio_window hL hεle hεs hsmall
  have hchi := hsmall.half_chi
  have hom := hsmall.omPrev_env
  have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
  have hAPrev := four_steerAPrevTol_le_one hW hL hDom hεs hsmall
  exact
  { slopeRatio_lo_pos := hpos
    half_le_chiRatLoR := by change (1 : ℝ) / 2 ≤ 1 - L.kChi * εs; linarith
    chiRatHiR_le_two := by change 3 / 2 + L.kChi * εs ≤ (2 : ℝ); linarith
    neg_one_le_wLoR := by change (-1 : ℝ) ≤ -(L.kOmegaPrev * εs); linarith
    wHiR_le := by change 1 + P.cLam + L.kOmegaPrev * εs ≤ 2 + P.cLam; linarith
    s11_aPrevTolA_le_one := by
      change 2 * BoxesGeneric.steerAPrevTol W L εs ≤ 1
      linarith
    s11_lenLoA_pos := by change (0 : ℝ) < 1 / 2; norm_num
    s11_phiTopLoR_nonneg := by
      change (0 : ℝ) ≤ 1 - L.kBlendDrift * εs
      have := hsmall.blend_chi1
      have := mul_pos hL.kGrowthDrift_pos hεs
      nlinarith }

/-- `HitsGapA` for the constants chosen from the letters. -/
theorem hitsGapA_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hDom : L.Dominates W P) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) :
    HitsGapA L εs W P N1 k (GrowthBoxConsts.ofLetters W L P ε εs) j := by
  obtain ⟨ha, hb, hs⟩ := slope_devs hL hεle hεs hsmall
  obtain ⟨hpos, _, _⟩ := slopeRatio_window hL hεle hεs hsmall
  have hGD : 0 < L.kGrowthDrift * εs := mul_pos hL.kGrowthDrift_pos hεs
  have hAPrev := four_steerAPrevTol_le_one hW hL hDom hεs hsmall
  exact
  { mu_pos := ha
    mu_lt_one := by nlinarith
    delta_nonneg := hb.le
    ratio_lo_le := le_rfl
    ratio_hi_ge := le_rfl
    phiPrevR_zero := rfl
    z2C_pos := by change (0 : ℝ) < 1 / 4; norm_num
    aPrevR_le_one := by
      change BoxesGeneric.growthAPrevTol L εs ≤ 1
      obtain ⟨_, h2, h3, _⟩ := aPrevTol_ladder hW hL hεs hAPrev
      linarith
    rLoR_pos := hpos
    chiHiR_pos := by change (0 : ℝ) < 1 + 2 * (L.kGrowthDrift * εs); linarith }

/-- `GrowthFactsA` for the constants chosen from the letters. -/
theorem growthFactsA_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    GrowthFactsA W P N1 k (HypConsts.ofLetters W L P εs)
      (GrowthBoxConsts.ofLetters W L P ε εs) j := by
  have hGD : 0 < L.kGrowthDrift * εs := mul_pos hL.kGrowthDrift_pos hεs
  have hcap := capFacts_ofLetters (L := L) hW hL hεs
  have hAPrev := four_steerAPrevTol_le_one hW hL hDom hεs hsmall
  have hOm : 0 ≤ (CapConsts.ofLetters W L εs).OmOldCoef :=
    le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) hcap.omOld_le_cap
  exact
  { psiCap := le_rfl
    normCapOne := hcap.normCapOne_one_le
    normCapCoef := hcap.normCapCoef_CK_le
    lenLo := by
      change (1 : ℝ) / 2 ≤ 1 - L.kZetaLen * εs; linarith [hsmall.zetaLen_half]
    lenLo_one := by change (1 : ℝ) / 2 ≤ 1; norm_num
    lenHi := by
      change 3 / 2 + L.kZetaLen * εs ≤ (2 : ℝ); linarith [hsmall.zetaLen_half]
    lenHi_one := by change (1 : ℝ) ≤ 2; norm_num
    zeta2Floor_pos := by change 0 < W.zeta2Lo; exact hW.zeta2Lo_pos
    lenLo_nonneg := by
      change 0 ≤ 1 - L.kZetaLen * εs
      linarith [hsmall.zetaLen_half]
    ThetaOld := hcap.thetaOld_one_le
    OmegaCap_lo := by
      change -(2 * W.CW) ≤ 1 / 3 - L.kOmegaLand * εs
      have : 1 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
      linarith [hsmall.omLand_small]
    OmegaCap_nonneg := hOm
    chi_lo := by change 1 - L.kGrowthDrift * εs ≤ (1 : ℝ); linarith
    chi_hi := by change (1 : ℝ) ≤ 1 + 2 * (L.kGrowthDrift * εs); linarith
    aPrev := by
      change L.kClock * εs ≤ (L.kClock + 4 * L.kRhoIncr) * εs
      have := mul_pos hL.kRhoIncr_pos hεs
      nlinarith
    aPrev_nonneg := (aPrevTol_ladder hW hL hεs hAPrev).1
    OmOld_lo := by
      change W.cW ≤ 1 / 3 - L.kOmegaLand * εs
      have h := hsmall.omega_window.1
      have h2 : (L.kOmegaLand + L.kOmegaIncr) * εs ≤
          max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * εs :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hεs.le
      have h3 : 0 ≤ L.kOmegaIncr * εs := (mul_pos hL.kOmegaIncr_pos hεs).le
      nlinarith
    aTolLand_nonneg := by change 0 ≤ L.kClock * εs; exact (mul_pos hL.kClock_pos hεs).le
    b1_rhoDrift_floor_nonpos := le_rfl }

/-- Room in the letters for the starting states of the blend and steer: the covector length windows
after the growth and blend drifts fit the steer edges, and the previous vorticity drift fits
`kBlendPrev εs`. -/
structure InitBSRoom (W : LemmaSWindows) (L : StageLetters) (ε εs : ℝ) : Prop where
  /-- The growth and blend losses leave room above the newest length lower edge. -/
  lenTop_lo : 1 - 3 * (L.kChi * εs) ≤
    (1 - L.kGrowthDrift * εs) * Real.exp (-(BoxesGeneric.blendInnerDrift W L * εs))
  /-- The growth and blend gains fit below the newest length upper edge. -/
  lenTop_hi : (1 + 2 * (L.kGrowthDrift * εs)) *
      Real.exp (BoxesGeneric.blendInnerDrift W L * εs) ≤ 3 / 2 + 4 * (L.kChi * εs)
  /-- The sharp length-ratio loss leaves the newest covector above its lower edge. -/
  len_lo : 1 - 3 * (L.kChi * εs) ≤ (1 - 2 * (L.kChi * εs)) *
    ((1 - L.kGrowthDrift * εs) * Real.exp (-(BoxesGeneric.blendInnerDrift W L * εs)))
  /-- The sharp length-ratio gain keeps the newest covector below its upper edge. -/
  len_hi : (3 / 2 + 2 * (L.kChi * εs)) * ((1 + 2 * (L.kGrowthDrift * εs)) *
      Real.exp (BoxesGeneric.blendInnerDrift W L * εs)) ≤ 3 / 2 + 4 * (L.kChi * εs)
  /-- The blend drift of the previous vorticity fits its prescribed tolerance. -/
  omPrev_drift : 2 * (1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (Real.exp 1 * L.kF * εs) ≤
    L.kBlendPrev * εs

/-- For `0 ≤ y ≤ 1/2`, `1/(1 - y) ≤ 1 + 2y`. -/
theorem one_div_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : 1 / (1 - y) ≤ 1 + 2 * y := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `InitBSRoom` from the letter ranges and `SmallEnough`. -/
theorem initBSRoom_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) : InitBSRoom W L ε εs := by
  have hGD := hL.kGrowthDrift_pos; have hBP := hL.kBlendPrev_pos
  have hE23 := hL.kE23_pos; have hE1 := hL.kE1_pos; have hKF := hL.kF_pos
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hbid_eq : BoxesGeneric.blendInnerDrift W L =
      (L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev := rfl
  have hbid0 : 0 ≤ BoxesGeneric.blendInnerDrift W L := StageLetters.blendInnerDrift_nonneg hW hL
  have hdom : 12 * L.kGrowthDrift + 6 * BoxesGeneric.blendInnerDrift W L ≤ L.kChi := by
    have h1 := hDom.kBlendDrift_dom; have h2 := hDom.kChi1_dom; have h3 := hDom.kChi1_share
    rw [hbid_eq]; nlinarith
  have htilt : (L.kGrowthDrift + 2 * BoxesGeneric.blendInnerDrift W L + 3 * L.kF) * εs ≤
      1 / 4 := by rw [hbid_eq]; exact hsmall.tiltfloor_small
  have hchi := hsmall.chi_16th
  have hε0 := hεs.le
  set g : ℝ := L.kGrowthDrift * εs with hg
  set b : ℝ := BoxesGeneric.blendInnerDrift W L * εs with hb
  set c : ℝ := L.kChi * εs with hc
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg hbid0 hε0
  have hc0 : 0 ≤ c := by rw [hc]; exact (mul_pos hL.kChi_pos hεs).le
  have hg4 : g ≤ 1 / 4 := by nlinarith
  have hb8 : b ≤ 1 / 8 := by nlinarith
  have hdom' : 12 * g + 6 * b ≤ c := by nlinarith
  have hexp_lo : 1 - b ≤ Real.exp (-b) := by have := Real.add_one_le_exp (-b); linarith
  have hexp_hi : Real.exp b ≤ 1 + 2 * b :=
    (Real.exp_bound_div_one_sub_of_interval hb0 (by linarith)).trans
      (one_div_one_sub_le hb0 (by linarith))
  have hup : (1 + 2 * g) * Real.exp b ≤ 1 + 2 * g + 3 * b := by
    have h1 : (1 + 2 * g) * Real.exp b ≤ (1 + 2 * g) * (1 + 2 * b) :=
      mul_le_mul_of_nonneg_left hexp_hi (by linarith)
    nlinarith
  have hlow : 1 - g - b ≤ (1 - g) * Real.exp (-b) := by
    have h1 : (1 - g) * (1 - b) ≤ (1 - g) * Real.exp (-b) :=
      mul_le_mul_of_nonneg_left hexp_lo (by linarith)
    nlinarith
  refine
    { lenTop_lo := ?_
      lenTop_hi := ?_
      len_lo := ?_
      len_hi := ?_
      omPrev_drift := ?_ }
  · change 1 - 3 * c ≤ (1 - g) * Real.exp (-b)
    linarith
  · change (1 + 2 * g) * Real.exp b ≤ 3 / 2 + 4 * c
    linarith
  · change 1 - 3 * c ≤ (1 - 2 * c) * ((1 - g) * Real.exp (-b))
    have h1 : (1 - 2 * c) * (1 - g - b) ≤ (1 - 2 * c) * ((1 - g) * Real.exp (-b)) :=
      mul_le_mul_of_nonneg_left hlow (by linarith)
    nlinarith [mul_nonneg hc0 (add_nonneg hg0 hb0)]
  · change (3 / 2 + 2 * c) * ((1 + 2 * g) * Real.exp b) ≤ 3 / 2 + 4 * c
    have h1 : (3 / 2 + 2 * c) * ((1 + 2 * g) * Real.exp b) ≤
        (3 / 2 + 2 * c) * (1 + 2 * g + 3 * b) :=
      mul_le_mul_of_nonneg_left hup (by linarith)
    nlinarith [mul_nonneg hc0 (add_nonneg hg0 hb0)]
  · show 2 * (1 + 2 * BoxesGeneric.blendAPrevTol W L εs) * (Real.exp 1 * L.kF * εs) ≤
      L.kBlendPrev * εs
    have hAPrev := four_steerAPrevTol_le_one hW hL hDom hεs hsmall
    obtain ⟨_, _, h2, _⟩ := aPrevTol_ladder hW hL hεs hAPrev
    have heF : 0 ≤ Real.exp 1 * L.kF * εs := by positivity
    have hBPd := hDom.kBlendPrev_dom
    nlinarith [mul_le_mul_of_nonneg_right hBPd hε0]

/-- `InitBSFactsA` for the constants chosen from the letters. -/
theorem initBSFactsA_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hPW : P.Compatible W) (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    InitBSFactsA W P N1 k (GrowthBoxConsts.ofLetters W L P ε εs)
      (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) j := by
  have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
  have hAPrev := four_steerAPrevTol_le_one hW hL hDom hεs hsmall
  have hroom : InitBSRoom W L ε εs := initBSRoom_ofLetters hW hL hDom hεs hsmall
  have hGD : 0 < L.kGrowthDrift * εs := mul_pos hL.kGrowthDrift_pos hεs
  have hBD : 0 < L.kBlendDrift * εs := mul_pos hL.kBlendDrift_pos hεs
  have hkc : 0 < L.kChi * εs := mul_pos hL.kChi_pos hεs
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hbid : 0 ≤ BoxesGeneric.blendInnerDrift W L := StageLetters.blendInnerDrift_nonneg hW hL
  have hbidε : 0 ≤ BoxesGeneric.blendInnerDrift W L * εs := mul_nonneg hbid hεs.le
  have hOP := hDom.kOmegaPrev_dom
  have hBP := hDom.kBlendPrev_dom
  have hBDd := hDom.kBlendDrift_dom
  have heF : 0 ≤ Real.exp 1 * L.kF := (mul_pos (Real.exp_pos 1) hL.kF_pos).le
  have hCT : 0 < W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
  have hbud : L.kGrowthDrift + BoxesGeneric.blendInnerDrift W L + Real.exp 1 * L.kF ≤
      L.kBlendDrift := by
    change L.kGrowthDrift + ((L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev) +
      Real.exp 1 * L.kF ≤ L.kBlendDrift
    nlinarith [hL.kBlendPrev_pos]
  exact
  { b_pTop := ⟨le_rfl, by
      change (1 : ℝ) ≤ Real.exp W.GallHi
      exact Real.one_le_exp (by linarith [hW.Ghi_gt, hW.GallHi_ge, hW.vbar_gt])⟩
    b_psiCap := by
      change P.psiPlus ≤ 1
      unfold DesignParams.psiPlus
      linarith [hPW.sStar_le, hPW.zPlus_le]
    b_lenLo := le_rfl
    b_lenHi := le_rfl
    b_z2 := le_rfl
    b_rhoTopDrift := hbidε
    b_aPrev := (aPrevTol_ladder hW hL hεs hAPrev).2.1
    b_rhoDriftPrevR_nonneg := by
      change 0 ≤ (L.kRhoIncr + L.kRhoRate * W.CT) * εs
      have := hL.kRhoIncr_pos; have := mul_pos hL.kRhoRate_pos hCT; positivity
    b_aOld := by change L.kAmpHold * εs ≤ ε; exact hsmall.ampHold_eps
    s_pTop := ⟨by change Real.exp (-1) ≤ 1; exact Real.exp_le_one_iff.mpr (by norm_num), by
      change Real.exp W.GallHi ≤ Real.exp (W.GallHi + BoxesGeneric.steerPTopExp W)
      have hCphi : 0 ≤ W.Cphi := by
        have := hPW.Cphi_gt; have := hP.cLam_pos; have := hP.one_le_H2; nlinarith
      have : 0 ≤ BoxesGeneric.steerPTopExp W := by
        unfold BoxesGeneric.steerPTopExp
        have := hW.Cvth_gt; have := Real.pi_pos; positivity
      exact Real.exp_le_exp.mpr (by linarith)⟩
    s_psiMax := le_rfl
    s_lenLo := le_rfl
    s_lenHi := le_rfl
    s_z2 := le_rfl
    s_lenLo_pos := by change (0 : ℝ) < 1 / 2; norm_num
    s_chiLo_pos := by
      change (0 : ℝ) < 1 - L.kGrowthDrift * εs
      have := hsmall.blend_chi1; nlinarith
    s_lenTop_lo := hroom.lenTop_lo
    s_lenTop_hi := hroom.lenTop_hi
    s_rhoDriftPrev := by
      change (L.kRhoIncr + L.kRhoRate * W.CT) * εs ≤ (L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs
      have : 0 ≤ L.kRhoRate * W.CT := (mul_pos hL.kRhoRate_pos hCT).le
      nlinarith
    s_aPrev := (aPrevTol_ladder hW hL hεs hAPrev).2.2.1.le
    s_chiRat := ⟨by change 1 - L.kChi * εs ≤ (1 : ℝ); linarith,
      by change (1 : ℝ) ≤ 3 / 2 + L.kChi * εs; linarith⟩
    s_chiSharp := ⟨by change 1 - L.kChi * εs ≤ (1 : ℝ); linarith,
      by change (1 : ℝ) ≤ 3 / 2 + L.kChi * εs; linarith⟩
    s_w_lo := by
      change -(L.kOmegaPrev * εs) ≤ -(L.kBlendPrev * εs)
      nlinarith
    s_w_hi := by
      change L.kBlendPrev * εs ≤ 1 + P.cLam + L.kOmegaPrev * εs
      nlinarith [hP.cLam_pos]
    s_wSharp_lo := by
      change -(L.kOmegaPrev * εs) ≤ -(L.kBlendPrev * εs)
      nlinarith
    s_aOld := le_rfl
    b_rLo := le_rfl
    b_rHi := le_rfl
    b1_phiTop_lo_drift := by
      change 1 - L.kBlendDrift * εs ≤ 1 - L.kGrowthDrift * εs -
        BoxesGeneric.blendInnerDrift W L * εs - Real.exp 1 * L.kF * εs
      nlinarith
    b1_phiTop_hi_drift := by
      change 1 + BoxesGeneric.blendInnerDrift W L * εs + Real.exp 1 * L.kF * εs ≤
        1 + L.kBlendDrift * εs
      nlinarith
    b1_omPrev_drift := by
      change max (0 : ℝ) 0 + 2 * (1 + 2 * BoxesGeneric.blendAPrevTol W L εs) *
          (Real.exp 1 * L.kF * εs) ≤ L.kBlendPrev * εs
      rw [max_self, zero_add]
      exact hroom.omPrev_drift
    a3_chiSharpLoA_pos := by
      change (0 : ℝ) < 1 - 2 * (L.kChi * εs)
      linarith [hsmall.half_chi]
    s_len_lo := hroom.len_lo
    s_len_hi := hroom.len_hi
    b1_aPrevTolA_lt_one := by
      change 2 * BoxesGeneric.blendAPrevTol W L εs < 1
      obtain ⟨_, _, h3, _⟩ := aPrevTol_ladder hW hL hεs hAPrev
      linarith
    b1_aOldTolA_le_one := by change 2 * ε ≤ 1; linarith
    rb_phi_le := by
      change blendScale W + 2 * (BoxesGeneric.blendInnerDrift W L * εs) ≤
        1 - L.kGrowthDrift * εs
      have hbs : blendScale W ≤ 1 / 16 := by
        unfold blendScale
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hc1 := hDom.kChi1_dom
      have hc2 := hsmall.halfChi1
      nlinarith
    rb_aPrevTolA_le_one := by
      change 2 * BoxesGeneric.blendAPrevTol W L εs ≤ 1
      obtain ⟨_, _, h3, _⟩ := aPrevTol_ladder hW hL hεs hAPrev
      linarith
    rb_pTopLoR_le_one := le_rfl
    rb_slopeMu_nonneg := by change (0 : ℝ) ≤ 1 + 2 * ε; linarith
    s_lenLoR_half := by
      change (1 : ℝ) / 2 ≤ 1 - 3 * (L.kChi * εs); linarith [hsmall.chi_16th]
    s_pTopLoR_pos := by change (0 : ℝ) < Real.exp (-1); exact Real.exp_pos _ }

/-- Room for the steer deviation `δ`: `εs ≤ δ ≤ 1`, `kBlendPrev εs ≤ δ`, and the windows for `chi1`
and `v0` after the drifts fit in `1 ± δ`. -/
structure DevRoom (W : LemmaSWindows) (L : StageLetters) (εs δ : ℝ) : Prop where
  /-- The deviation allowance dominates the stage error size. -/
  epsS_le : εs ≤ δ
  /-- The deviation allowance is at most one. -/
  dev_le : δ ≤ 1
  /-- The initial normalized-vorticity tolerance fits the deviation allowance. -/
  W0 : L.kBlendPrev * εs ≤ δ
  /-- The lower initial covector-length estimate is at least `1 - δ`. -/
  chi1_lo : 1 - δ ≤ (1 - L.kGrowthDrift * εs) *
    Real.exp (-(BoxesGeneric.blendInnerDrift W L * εs))
  /-- The upper initial covector-length estimate is at most `1 + δ`. -/
  chi1_hi : (1 + 2 * (L.kGrowthDrift * εs)) *
    Real.exp (BoxesGeneric.blendInnerDrift W L * εs) ≤ 1 + δ
  /-- The lower initial slope-ratio estimate is at least `1 - δ`. -/
  v0_lo : 1 - δ ≤ (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs) * (1 - δ / 4) /
    ((1 + 2 * (L.kGrowthDrift * εs)) * Real.exp (BoxesGeneric.blendInnerDrift W L * εs))
  /-- The upper initial slope-ratio estimate is at most `1 + δ`. -/
  v0_hi : (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) * (1 + δ / 4) /
    ((1 - L.kGrowthDrift * εs) * Real.exp (-(BoxesGeneric.blendInnerDrift W L * εs))) ≤ 1 + δ

/-- `(1 + s1)(1 + s2)(1 + δ/4) ≤ (1 + δ)(1 - g)(1 - b)` when `8 (s1 + s2 + 2g + 2b) ≤ 3δ`. -/
private theorem devRoom_arith_hi {s1 s2 g b δ : ℝ} (hs10 : 0 ≤ s1) (hs20 : 0 ≤ s2) (hg0 : 0 ≤ g)
    (hb0 : 0 ≤ b) (hδ1 : δ ≤ 1) (hT : 8 * (s1 + s2 + 2 * g + 2 * b) ≤ 3 * δ) :
    (1 + s1) * (1 + s2) * (1 + δ / 4) ≤ (1 + δ) * ((1 - g) * (1 - b)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have l1 : (1 + s1) * (1 + s2) ≤ 1 + 11 / 8 * (s1 + s2) := by nlinarith
  have hδ' : (0 : ℝ) ≤ 1 + δ / 4 := by linarith
  have l2 : (1 + s1) * (1 + s2) * (1 + δ / 4) ≤ (1 + 11 / 8 * (s1 + s2)) * (1 + δ / 4) :=
    mul_le_mul_of_nonneg_right l1 hδ'
  have l3 : (1 + 11 / 8 * (s1 + s2)) * (1 + δ / 4) ≤ 1 + δ / 4 + 55 / 32 * (s1 + s2) := by nlinarith
  have hδ'' : (0 : ℝ) ≤ 1 + δ := by linarith
  have r1 : (1 + δ) * (1 - (g + b)) ≤ (1 + δ) * ((1 - g) * (1 - b)) := by
    nlinarith [mul_nonneg hδ'' (mul_nonneg hg0 hb0)]
  have r2 : 1 + δ - 2 * (g + b) ≤ (1 + δ) * (1 - (g + b)) := by nlinarith
  linarith

/-- `(1 - δ)(1 + 2g)(1 + 2b) ≤ (1 - s1)(1 - s2)(1 - δ/4)` under the same condition and `g ≤ 1/4`. -/
private theorem devRoom_arith_lo {s1 s2 g b δ : ℝ} (hs10 : 0 ≤ s1) (hs20 : 0 ≤ s2) (hg0 : 0 ≤ g)
    (hb0 : 0 ≤ b) (hδ1 : δ ≤ 1)
    (hT : 8 * (s1 + s2 + 2 * g + 2 * b) ≤ 3 * δ) :
    (1 - δ) * ((1 + 2 * g) * (1 + 2 * b)) ≤ (1 - s1) * (1 - s2) * (1 - δ / 4) := by
  have hg : g ≤ 1 / 4 := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hgb : 4 * g * b ≤ b := by nlinarith
  have hδ' : (0 : ℝ) ≤ 1 - δ := by linarith
  have hin : (1 + 2 * g) * (1 + 2 * b) ≤ 1 + 3 * (g + b) := by nlinarith
  have l1 : (1 - δ) * ((1 + 2 * g) * (1 + 2 * b)) ≤ (1 - δ) * (1 + 3 * (g + b)) :=
    mul_le_mul_of_nonneg_left hin hδ'
  have l2 : (1 - δ) * (1 + 3 * (g + b)) ≤ 1 + 3 * (g + b) - δ := by nlinarith
  have r1 : 1 - (s1 + s2) - δ / 4 ≤ (1 - (s1 + s2)) * (1 - δ / 4) := by nlinarith
  have hin2 : (1 - (s1 + s2)) ≤ (1 - s1) * (1 - s2) := by nlinarith [mul_nonneg hs10 hs20]
  have hδ4 : (0 : ℝ) ≤ 1 - δ / 4 := by linarith
  have r2 : (1 - (s1 + s2)) * (1 - δ / 4) ≤ (1 - s1) * (1 - s2) * (1 - δ / 4) :=
    mul_le_mul_of_nonneg_right hin2 hδ4
  linarith

/-- `DevRoom` from the linear room condition on the deviations. -/
private theorem devRoom_of_room {W : LemmaSWindows} {L : StageLetters} {εs δ : ℝ} (hL : L.Valid)
    (hεs : 0 < εs) (hδ1 : δ ≤ 1) (hεδ : εs ≤ δ) (hW0 : L.kBlendPrev * εs ≤ δ)
    (hg : L.kGrowthDrift * εs ≤ 1 / 4) (hb : BoxesGeneric.blendInnerDrift W L * εs ≤ 1 / 8)
    (hb0 : 0 ≤ BoxesGeneric.blendInnerDrift W L)
    (hchi : (2 * L.kGrowthDrift + 3 * BoxesGeneric.blendInnerDrift W L) * εs ≤ δ)
    (hv0 : 8 * ((L.kLogCoef + L.kEigen + 2 * L.kGrowthDrift +
      2 * BoxesGeneric.blendInnerDrift W L) * εs) ≤ 3 * δ) :
    DevRoom W L εs δ := by
  set g : ℝ := L.kGrowthDrift * εs with hgdef
  set b : ℝ := BoxesGeneric.blendInnerDrift W L * εs with hbdef
  set s1 : ℝ := L.kLogCoef * εs with hs1
  set s2 : ℝ := L.kEigen * εs with hs2
  have hg0 : 0 ≤ g := (mul_pos hL.kGrowthDrift_pos hεs).le
  have hb0' : 0 ≤ b := mul_nonneg hb0 hεs.le
  have hs10 : 0 ≤ s1 := (mul_pos hL.kLogCoef_pos hεs).le
  have hs20 : 0 ≤ s2 := (mul_pos hL.kEigen_pos hεs).le
  have hδ0 : 0 ≤ δ := hεs.le.trans hεδ
  have hT : 8 * (s1 + s2 + 2 * g + 2 * b) ≤ 3 * δ := by rw [hgdef, hbdef, hs1, hs2]; linarith
  have hexp_lo : 1 - b ≤ Real.exp (-b) := by cega
  have hexp_hi : Real.exp b ≤ 1 + 2 * b :=
    (Real.exp_bound_div_one_sub_of_interval hb0' (by linarith)).trans
      (one_div_one_sub_le hb0' (by linarith))
  have hexp_pos : 0 < Real.exp (-b) := Real.exp_pos _
  refine
    { epsS_le := hεδ
      dev_le := hδ1
      W0 := hW0
      chi1_lo := ?_
      chi1_hi := ?_
      v0_lo := ?_
      v0_hi := ?_ }
  · change 1 - δ ≤ (1 - g) * Real.exp (-b)
    have h1 : (1 - g) * (1 - b) ≤ (1 - g) * Real.exp (-b) :=
      mul_le_mul_of_nonneg_left hexp_lo (by linarith)
    nlinarith
  · change (1 + 2 * g) * Real.exp b ≤ 1 + δ
    have h1 : (1 + 2 * g) * Real.exp b ≤ (1 + 2 * g) * (1 + 2 * b) :=
      mul_le_mul_of_nonneg_left hexp_hi (by linarith)
    nlinarith
  · change 1 - δ ≤ (1 - s1) * (1 - s2) * (1 - δ / 4) / ((1 + 2 * g) * Real.exp b)
    have hden : 0 < (1 + 2 * g) * Real.exp b := mul_pos (by linarith) (Real.exp_pos _)
    rw [le_div_iff₀ hden]
    have hδ' : (0 : ℝ) ≤ 1 - δ := by linarith
    have hg2 : (0 : ℝ) ≤ 1 + 2 * g := by linarith
    have h1 : (1 - δ) * ((1 + 2 * g) * Real.exp b) ≤ (1 - δ) * ((1 + 2 * g) * (1 + 2 * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_hi hg2) hδ'
    have h2 := devRoom_arith_lo hs10 hs20 hg0 hb0' hδ1 hT
    linarith
  · change (1 + s1) * (1 + s2) * (1 + δ / 4) / ((1 - g) * Real.exp (-b)) ≤ 1 + δ
    have hden : 0 < (1 - g) * Real.exp (-b) := mul_pos (by linarith) hexp_pos
    rw [div_le_iff₀ hden]
    have hδ' : (0 : ℝ) ≤ 1 + δ := by linarith
    have hg2 : (0 : ℝ) ≤ 1 - g := by linarith
    have h1 : (1 + δ) * ((1 - g) * (1 - b)) ≤ (1 + δ) * ((1 - g) * Real.exp (-b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_lo hg2) hδ'
    have h2 := devRoom_arith_hi hs10 hs20 hg0 hb0' hδ1 hT
    linarith

/-- `DevRoom` for `δ = (1 + kRed + kChi1 + kW0 + kV0) εs`. -/
theorem devRoom_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) :
    DevRoom W L εs ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by
  have hLC := hL.kLogCoef_pos; have hEi := hL.kEigen_pos; have hGy := hL.kGyr_pos
  have hC1 := hL.kChi1_pos; have hW0p := hL.kW0_pos; have hV0p := hL.kV0_pos
  have hRd := hL.kRed_pos; have hGD := hL.kGrowthDrift_pos; have hBP := hL.kBlendPrev_pos
  have hE23 := hL.kE23_pos; have hE1 := hL.kE1_pos; have hKF := hL.kF_pos
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hV0 := hDom.kV0_dom2
  have hGyr := hDom.kGyr_dom
  have hEpsA := hL.kEpsA_pos
  have hChi1 := hDom.kChi1_dom
  have hBD := hDom.kBlendDrift_dom
  have hW0d := hDom.kW0_dom
  have htilt := hsmall.tiltfloor_small
  have hbox := hsmall.box_half
  have hbid_eq : BoxesGeneric.blendInnerDrift W L =
      (L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev := rfl
  have hbid0 : 0 ≤ BoxesGeneric.blendInnerDrift W L := StageLetters.blendInnerDrift_nonneg hW hL
  have h33 : (33 : ℝ) ≤ 1 + 2 * L.kGyr := by linarith
  have hA : 1 + (L.kLogCoef + L.kEigen) ≤ (1 + L.kLogCoef) * (1 + L.kEigen) := by nlinarith
  have hstep1 : 33 * (1 + (L.kLogCoef + L.kEigen)) ≤
      (1 + L.kLogCoef) * (1 + L.kEigen) * (1 + 2 * L.kGyr) := by
    calc 33 * (1 + (L.kLogCoef + L.kEigen)) = (1 + (L.kLogCoef + L.kEigen)) * 33 := by ring
      _ ≤ (1 + L.kLogCoef) * (1 + L.kEigen) * (1 + 2 * L.kGyr) :=
          mul_le_mul hA h33 (by norm_num) (by positivity)
  have hstep2 : 33 * (1 + (L.kLogCoef + L.kEigen)) * (1 + 2 * L.kChi1) ≤ 1 + L.kV0 :=
    (mul_le_mul_of_nonneg_right hstep1 (by positivity)).trans hV0
  have hKV0 : 32 + 33 * (L.kLogCoef + L.kEigen) + 66 * L.kChi1 ≤ L.kV0 := by
    nlinarith [mul_nonneg (add_nonneg hLC.le hEi.le) hC1.le]
  have hBlo : 33 + 33 * (L.kLogCoef + L.kEigen) + 67 * L.kChi1 + L.kW0 ≤
      1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by linarith
  clear hV0 hstep1 hstep2 hA h33 hKV0
  have hε0 := hεs.le
  have r1 : (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ 1 := by linarith
  have r2 : εs ≤ (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs := by cas
  have r3 : L.kBlendPrev * εs ≤ (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  have r4 : L.kGrowthDrift * εs ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right
      (show L.kGrowthDrift ≤ L.kGrowthDrift + 2 * BoxesGeneric.blendInnerDrift W L + 3 * L.kF
        by linarith) hε0
    linarith
  have r5 : BoxesGeneric.blendInnerDrift W L * εs ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right
      (show 2 * BoxesGeneric.blendInnerDrift W L ≤
        L.kGrowthDrift + 2 * BoxesGeneric.blendInnerDrift W L + 3 * L.kF by linarith) hε0
    linarith
  have r6 : (2 * L.kGrowthDrift + 3 * BoxesGeneric.blendInnerDrift W L) * εs ≤
      (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  have r7 : 8 * ((L.kLogCoef + L.kEigen + 2 * L.kGrowthDrift +
      2 * BoxesGeneric.blendInnerDrift W L) * εs) ≤
      3 * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by
    have h := mul_le_mul_of_nonneg_right
      (show 8 * (L.kLogCoef + L.kEigen + 2 * L.kGrowthDrift +
          2 * BoxesGeneric.blendInnerDrift W L) ≤ 3 * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0)
        by linarith) hε0
    linarith
  exact devRoom_of_room hL hεs r1 r2 r3 r4 r5 hbid0 r6 r7

/-- `SteerDataFactsA` for the constants chosen from the letters. -/
theorem steerDataFactsA_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs δ : ℝ} (hL : L.Valid) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hdev : DevRoom W L εs δ) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) :
    SteerDataFactsA W P N1 k (HypConsts.ofLetters W L P εs)
      (GrowthBoxConsts.ofLetters W L P ε εs) (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) j εs δ := by
  obtain ⟨hpos, _, _⟩ := slopeRatio_window hL hεle hεs hsmall
  have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans' hεle |>.trans (min_le_left _ _)
  have hko : 0 < L.kOmegaPrev * εs := mul_pos hL.kOmegaPrev_pos hεs
  have hchi := hsmall.half_chi
  have hom := hsmall.omPrev_env
  exact
  { env_chiLo := by change (1 : ℝ) / 2 ≤ 1 - L.kChi * εs; linarith
    env_chiHi := by change 3 / 2 + L.kChi * εs ≤ (2 : ℝ); linarith
    env_wLo := by change (-1 : ℝ) ≤ -(L.kOmegaPrev * εs); linarith
    env_wHi := by change 1 + P.cLam + L.kOmegaPrev * εs ≤ 2 + P.cLam; linarith
    chi1_pos := by
      change (0 : ℝ) < 1 - L.kGrowthDrift * εs
      have := hsmall.blend_chi1
      have := mul_pos hL.kBlendDrift_pos hεs
      nlinarith
    chi1_lo := hdev.chi1_lo
    chi1_hi := hdev.chi1_hi
    W0 := hdev.W0
    slope_pos := hpos
    pTop_pos := by change (0 : ℝ) < 1; norm_num
    v0_lo := hdev.v0_lo
    v0_hi := hdev.v0_hi
    epsS_le := hdev.epsS_le
    dev_le := hdev.dev_le }

end GrowthSlotsOfLetters
end StageAux
end Skeleton
end AffineCore
