/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.ClockPos
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState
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
# Upper clock bound at landing from the standing assumptions

The clock size `σ_j²` at the end of stage `j` is the length of the full gradient `Gbelow`, the top
layer plus the base plus the older layers. `top_plus_old_le_CSig` bounds that sum by `CSig N^β`, the
upper edge of the clock window, for leaf data in standing. The old layers enter through
`ClockPos.oldTermBound` and contribute a margin of order `εs²` (`old_margin_of_standing`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClockHiStanding

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting

/-- For leaf data in standing, the old-layer margin `(1 + tolerances) (εs² / (1 - εs²)) cSig` is at
most `kClock εs` times the top layer's gradient factor. -/
private theorem old_margin_of_standing (d : LeafData) (hst : GenStanding d)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA) :
    (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
      (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig ≤
      d.L.kClock * d.epsS * ((3 / 2 + d.L.kAmpLand * d.epsS) *
        Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS)) := by
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hε := hst.hε
  have hεle : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hsmall := hst.hsmall.aPrevTol_small
  have hkC := hst.hDom.one_le_kClock
  have hvb := hst.hW.vbar_gt
  have hGlo := hst.hW.Glo_lt
  have hkA : 0 ≤ d.L.kAmpLand * d.epsS := (mul_pos hst.hL.kAmpLand_pos hεs).le
  have hO : d.cS.carried.aOldTolR = d.eps := by rw [hst.hcSeq]; rfl
  have hPv : d.cS.carried.aPrevTolR = (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
      Real.exp (d.L.kARate * d.W.CT * d.epsS) - 1 := by
    rw [hst.hcSeq]; rfl
  have hkE : 0 ≤ BoxesGeneric.blendAPrevTol d.W d.L d.epsS ∧
      BoxesGeneric.blendAPrevTol d.W d.L d.epsS ≤ 1 / 2 := by
      unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
      have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos; have h3 := hst.hL.kARate_pos
      have hCT : 0 < d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
      have hh := hst.hsmall.epsA_half
      constructor
      · positivity
      · nlinarith [hLad, mul_pos h3 hCT, hεs]
  obtain ⟨_, hkE2⟩ := hkE
  have hkE0 : 0 ≤ d.L.kEpsA * d.epsS := (mul_pos hst.hL.kEpsA_pos hεs).le
  have hexp14 : Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤ Real.exp (1 / 4) :=
    Real.exp_le_exp.2 (by linarith)
  have he14 : Real.exp (1 / 4) ≤ 4 / 3 := by cega
  have hP1 : d.cS.carried.aPrevTolR ≤ 1 := by nlinarith
  have hT : 1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2 ≤ 5 / 2 := by nlinarith
  have h1ε : 0 < 1 - d.epsS ^ 2 := by nlinarith
  have hq : d.epsS ^ 2 / (1 - d.epsS ^ 2) ≤ 2 / 3 * d.epsS := by
    rw [div_le_iff₀ h1ε]; nlinarith
  have hc : d.W.cSig ≤ Real.exp 2 := by
    unfold LemmaSWindows.cSig
    exact Real.exp_le_exp.2 (by linarith [I0_le_one])
  have hE : Real.exp (5 / 2) ≤ Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS) :=
    Real.exp_le_exp.2 (by linarith)
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have hsplit : Real.exp (5 / 2) = Real.exp 2 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  calc (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
        (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig
      ≤ (5 / 2) * (2 / 3 * d.epsS) * Real.exp 2 := by
        apply mul_le_mul (mul_le_mul hT hq (div_nonneg (sq_nonneg _) h1ε.le) (by norm_num)) hc
          (Real.exp_pos _).le (by positivity)
    _ = 5 / 3 * (d.epsS * Real.exp 2) := by ring
    _ ≤ (3 / 2 * Real.exp (1 / 2)) * (d.epsS * Real.exp 2) :=
        mul_le_mul_of_nonneg_right (by linarith [hhalf]) (by positivity)
    _ = 1 * d.epsS * ((3 / 2 + 0) * (Real.exp 2 * Real.exp (1 / 2))) := by ring
    _ ≤ d.L.kClock * d.epsS *
        ((3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS)) := by
        rw [← hsplit]
        apply mul_le_mul (mul_le_mul_of_nonneg_right hkC hεs.le)
            (mul_le_mul (by linarith) hE (Real.exp_pos _).le (by linarith))
          (by positivity) (by positivity)

/-- For leaf data in standing, the top layer's gradient bound plus `|A0|` plus the old-layer terms
is at most `CSig N^β`, the upper edge of the clock window. -/
private theorem top_plus_old_le_CSig (d : LeafData) (hst : GenStanding d)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA) :
    (3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS) *
        (N d.P d.N1 (d.j + 1) * (Readout.stageSetup d.pd d.j).inp.target) +
      |(Readout.stageSetup d.pd d.j).P.A0| +
      ∑ i ∈ Finset.univ.erase (Fin.last d.j), ClockPos.oldTermBound d.cS d.pd d.j i ≤
      d.W.CSig * N d.P d.N1 (d.j + 1) ^ beta := by
  have hpre := PreStanding.of hst
  have hεs := hst.hεs
  have htO : 0 ≤ d.cS.carried.aOldTolR := by rw [hst.hcSeq]; exact hst.hε.le
  have htP : 0 ≤ d.cS.carried.aPrevTolR := by
    rw [hst.hcSeq]
    change 0 ≤ (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
        Real.exp (d.L.kARate * d.W.CT * d.epsS) - 1
    have hkE : 0 ≤ BoxesGeneric.blendAPrevTol d.W d.L d.epsS ∧
        BoxesGeneric.blendAPrevTol d.W d.L d.epsS ≤ 1 / 2 := by
      unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
      have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos; have h3 := hst.hL.kARate_pos
      have hCT : 0 < d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
      have hh := hst.hsmall.epsA_half
      constructor
      · positivity
      · nlinarith [hLad, mul_pos h3 hCT, hεs]
    obtain ⟨hkE1, _⟩ := hkE
    have hkR : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by
      have := hst.hL.kARate_pos; have := hst.hW.CS_gt
      have : 0 < d.W.CT := by unfold LemmaSWindows.CT; linarith
      positivity
    have : 1 ≤ (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
        Real.exp (d.L.kARate * d.W.CT * d.epsS) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul (by linarith) (Real.one_le_exp hkR) zero_le_one (by linarith)
    linarith
  have hlac := oldLayers_lacunary hpre htP htO
  have hmarg := old_margin_of_standing d hst hLad
  have hwin := hst.hsmall.clock_window.2
  have htgt : N d.P d.N1 (d.j + 1) * (Readout.stageSetup d.pd d.j).inp.target =
      N d.P d.N1 (d.j + 1) ^ beta := by
    rw [← inputs_Nlay_eq d]; exact nlay_mul_target_eq hst
  have hNβ : 0 ≤ N d.P d.N1 (d.j + 1) ^ beta :=
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_N_of_standing hst _ (by omega))) _).le
  unfold ClockPos.oldTermBound
  rw [htgt, add_assoc]
  set E := (3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS)
  set Nb := N d.P d.N1 (d.j + 1) ^ beta
  have h1 := mul_le_mul_of_nonneg_right hmarg hNβ
  have h2 := mul_le_mul_of_nonneg_right hwin hNβ
  nlinarith [hlac, h1, h2, hNβ]

/-- `top_plus_old_le_CSig` with any factor `E` below the top layer's gradient factor in place of
it. -/
theorem top_plus_old_le_CSig_of (d : LeafData) (hst : GenStanding d)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA) {E : ℝ}
    (hE : E ≤ (3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS)) :
    E * (N d.P d.N1 (d.j + 1) * (Readout.stageSetup d.pd d.j).inp.target) +
      |(Readout.stageSetup d.pd d.j).P.A0| +
      ∑ i ∈ Finset.univ.erase (Fin.last d.j), ClockPos.oldTermBound d.cS d.pd d.j i ≤
      d.W.CSig * N d.P d.N1 (d.j + 1) ^ beta := by
  have h := top_plus_old_le_CSig d hst hLad
  have htgt : N d.P d.N1 (d.j + 1) * (Readout.stageSetup d.pd d.j).inp.target =
      N d.P d.N1 (d.j + 1) ^ beta := by
    rw [← inputs_Nlay_eq d]; exact nlay_mul_target_eq hst
  have hNβ : 0 ≤ N d.P d.N1 (d.j + 1) * (Readout.stageSetup d.pd d.j).inp.target := by
    rw [htgt]
    exact (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_N_of_standing hst _ (by omega))) _).le
  have := mul_le_mul_of_nonneg_right hE hNβ
  linarith

/-- For leaf data in standing, the recovered steer tolerance `aPrevTolR` of the previous gradient
ratio is at most one. -/
theorem aPrevTolR_le_one (d : LeafData) (hst : GenStanding d)
    (hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA) :
      d.cS.carried.aPrevTolR ≤ 1 := by
  have hεs := hst.hεs
  have hsmall := hst.hsmall.aPrevTol_small
  have hPv : d.cS.carried.aPrevTolR = (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) *
      Real.exp (d.L.kARate * d.W.CT * d.epsS) - 1 := by
    rw [hst.hcSeq]; rfl
  have hkE : 0 ≤ BoxesGeneric.blendAPrevTol d.W d.L d.epsS ∧
      BoxesGeneric.blendAPrevTol d.W d.L d.epsS ≤ 1 / 2 := by
      unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
      have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos; have h3 := hst.hL.kARate_pos
      have hCT : 0 < d.W.CT := by unfold LemmaSWindows.CT; linarith [hst.hW.CS_gt]
      have hh := hst.hsmall.epsA_half
      constructor
      · positivity
      · nlinarith [hLad, mul_pos h3 hCT, hεs]
  obtain ⟨_, hkE2⟩ := hkE
  have hkE0 : 0 ≤ d.L.kEpsA * d.epsS := (mul_pos hst.hL.kEpsA_pos hεs).le
  have hexp14 : Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤ Real.exp (1 / 4) :=
    Real.exp_le_exp.2 (by linarith)
  have he14 : Real.exp (1 / 4) ≤ 4 / 3 := by cega
  rw [hPv]
  have : (1 + BoxesGeneric.blendAPrevTol d.W d.L d.epsS) * Real.exp (d.L.kARate * d.W.CT * d.epsS) ≤
      (3 / 2) * (4 / 3) :=
    mul_le_mul (by linarith) (le_trans hexp14 he14) (Real.exp_pos _).le (by norm_num)
  linarith

end ClockHiStanding
end StageAux
end Skeleton
end AffineCore
