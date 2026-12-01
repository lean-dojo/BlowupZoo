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

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The growth budgets in standing

In standing, every budget that the growth recovery of a later stage needs holds: the compact,
covector, previous amplitude ratio, angle, norm, older tilt and top budgets of `RecoverGParent` and
`RecoverGTop`. They are read off the growth facts and the box constants of the leaf datum. The last
lemma bounds `rho` of the newest layer along a growth run by `chiRate` times the horizon.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RecoverGBudgetsOfStanding

open BoxesGrowth RecoverGParent Protocol Leaves

/-- In standing, the compact budget of the growth recovery holds. -/
theorem compactBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    CompactBudget d :=
  ⟨hst.hcG.b1_omOld_le_cap, hst.hcG.b1_thetaOld_one_le⟩

/-- In standing, the covector budget of the growth recovery holds. -/
theorem zetaBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    ZetaBudget d :=
  ⟨hst.growthFacts.b1_zeta_lo, hst.growthFacts.b1_zeta_hi, hst.growthFacts.b1_zeta_z2,
    hst.hcG.b1_top_lenLo, hst.hcG.b1_top_lenHi, hst.growthFacts.b1_top_tilt_lt,
    hst.growthFacts.b1_top_z2, hst.hcG.b1_lenLo_pos, hst.hcG.z2C_eighth⟩

/-- In standing, the budget for the amplitude ratio of the layer below the newest holds. -/
theorem aratioPrevBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    AratioPrevBudget d := by
  have hb := box_eq_ofLetters d hst
  refine ⟨hst.hcG.b1_aTolLand_le_one, ?_, ?_, hst.growthFacts.b1_aratioPrev_hi,
    hst.growthFacts.b1_aratioPrev_lo⟩
  · rw [hb, hst.hCdef]
    dsimp only [Consts.ofLetters, BoxesGeneric.growthAPrevTol, StageAnalysis.HypConsts.ofLetters]
    have h1 := hst.hL.kRhoIncr_pos
    have hεs := hst.hεs
    nlinarith
  · rw [hb]; dsimp only [Consts.ofLetters, BoxesGeneric.growthAPrevTol]
    have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos; have hεs := hst.hεs
    positivity

/-- In standing, the budget for the angle `psi` holds. -/
theorem psiCapBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    PsiCapBudget d :=
  ⟨hst.hcG.b1c_psiTol_le_one, hst.growthFacts.b1c_psiCap⟩

/-- In standing, the flow map norm budget holds. -/
theorem normBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    NormBudget d :=
  ⟨hst.growthFacts.b1c_norm_below, hst.growthFacts.b1c_norm_top, hst.hcG.b1c_CK_nonneg⟩

/-- In standing, the fine budget for the older tilts holds. -/
theorem thetaOldBudgetFine_of_standing (d : LeafData) (hst : GenStanding d) :
    ThetaOldBudgetFine d :=
  ⟨hst.hcG.b1c_aOldA_nonneg, hst.hcG.b1c_aOldA_lt_one, hst.growthFacts.b1c_thetaOldFine_cap⟩

/-- In standing, the assumed upper band of the top relative tilt times the planting angle is at most
`π/2`. -/
private theorem vthTopHi_of_standing (d : LeafData) (hst : GenStanding d) :
    d.cG.box.vthTopHiA * Readout.tiltS d.pd d.j ≤ Real.pi / 2 := by
  have hb := box_eq_ofLetters d hst
  have h := hst.growthFacts.b1_top_tilt_lt
  have e2 : d.cG.box.phiTopA2 = d.cG.box.vthTopHiA := by rw [hb]; rfl
  have e1 : 0 ≤ d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := by
    have hφ : 0 ≤ d.cG.box.phiTopA1 := by
      rw [hb]; change (0 : ℝ) ≤ 2 * (d.W.Cphi + d.W.Cvth)
      have h1 : 0 < d.W.Cphi := lt_of_le_of_lt (by
        have := hst.hP.one_le_H2; have := hst.hP.cLam_pos; positivity) hst.hPW.Cphi_gt
      linarith [hst.hW.Cvth_gt]
    exact mul_nonneg hφ (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).varpi_pos.le
  have h' : d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
      d.cG.box.phiTopA2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) < Real.pi / 2 := h
  have es : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := by rfl
  rw [e2, es] at h'
  linarith

/-- In standing, the budget for the newest layer holds. -/
theorem topBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    TopBudget d :=
  ⟨hst.hcG.b1c_chiLoA_pos, hst.hcG.b1c_aPrevA_nonneg, hst.hcG.b1c_slopeMu_lt_one,
    vthTopHi_of_standing d hst, hst.growthFacts.b1c_top_theta, hst.growthFacts.b1c_top_omega⟩

/-- In standing, the budget for the top relative tilt holds. -/
theorem vthTopBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    RecoverGTop.VthTopBudget d :=
  ⟨⟨hst.hcG.b1_vthTopLoA_nonneg, hst.hcG.b1_vthTopHiR_one_le, hst.hcG.b1_vthTopLoR_le_one,
      hst.hcG.b1_OmOldLoA_nonneg, hst.hcG.b1_phiTopR1_nonneg, hst.hcG.b1_phiTopR2_one_le,
      hst.growthFacts.b1_chart_top, by
        have h := vthTopHi_of_standing d hst
        have es : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := by
          rfl
        rw [es]; exact h⟩,
    hst.growthFacts.b1_vthTop_drift⟩

/-- In standing, the sign budget of the newest layer holds with the lower tilt `vthTopLoR tiltS` and
the factor `1 - aPrevR`. -/
theorem topSignsBudget_of_standing (d : LeafData) (hst : GenStanding d) :
    TopSignsBudget d (d.cG.box.vthTopLoR * Readout.tiltS d.pd d.j) (1 - d.cG.box.aPrevR) := by
  have hj := hst.one_le
  have hb := box_eq_ofLetters d hst
  have hloR : 0 < d.cG.box.vthTopLoR := by
    rw [hb]; change (0 : ℝ) < 1 - d.L.kGrowthDrift * d.epsS
    have h := hst.hsmall.blend_chi1
    have h2 : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hst.hεs).le
    nlinarith
  have hs := (RecoverGTop.s_top_window d hst).1
  have es : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) = Readout.tiltS d.pd d.j := by rfl
  rw [es] at hs
  refine ⟨mul_pos hloR hs, vthTopHi_of_standing d hst, ?_, ?_⟩
  · rw [hb]; dsimp only [Consts.ofLetters, BoxesGeneric.growthAPrevTol]
    have h1 := hst.hDom.kAmpHold_dom
    have h2 := hst.hsmall.ampHold_eps
    have h3 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
    have h4 := hst.hL.kLogPHold_pos
    have h5 := hst.hL.kClock_pos
    have hεs := hst.hεs
    nlinarith
  · have h := RecoverGTop.A0_lt_gNumG d hst hst.hCdef
    have eA : (Readout.stageSetup d.pd d.j).P.A0 = d.P.A0 :=
      Skeleton.ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
    have eσ : Readout.sigma d.pd (d.j - 1) = RecoverGTop.sigJ d := RecoverGTop.sigJ_eq d hj
    have esA : Readout.tiltS d.pd d.j = RecoverGTop.sAngG d := by
      rw [← es]; exact RecoverGTop.sAngG_eq d
    have eR : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hb]; rfl
    have eV : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hb]; rfl
    rw [eA, eσ, esA, eR, eV]
    unfold RecoverGTop.gNumG RecoverGTop.aPrevTolG at h
    exact h

/-- In standing, along a growth run, `|rho|` of the newest layer is at most `chiRate` times the
horizon. -/
theorem abs_rho_top_le_of_standing (d : LeafData) (hst : GenStanding d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    |Readings.rho (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)| ≤
      GrowthRates.chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon :=
  abs_rho_top_le_of d hst (RecoverGTop.chartBudgetG_of_standing d hst) hc hrun ht

end AffineCore.Skeleton.StageAux.RecoverGBudgetsOfStanding
