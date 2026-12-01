/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.InstanceFacts

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.BudgetsOfLetters
import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.GenDict
public import AffineCore.Skeleton.Framework.StageAux.GenStandingOf
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# Box slots of a generic stage

Two slots about the box constants chosen from the letters: `BoxSideSlot` (positive planted slope and
amplitude) and `GrowthBoxSlot` (the growth constants are adequate and the growth fact bundles hold).
Together they give the slot `GenStandingOf.BoxFactsSlot` (`boxFactsSlot_of`), through the blend and
steer leaf facts `BoxesGeneric.LeafFacts` (`leafFacts_of`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenBoxSlots

open Protocol Protocol.StageSetup Leaves

/-- At stage `n` the planted slope `u*` and the seed amplitude are positive. -/
structure BoxSideFacts (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The planted growing-mode slope at protocol stage `n` is positive. -/
  ustar_pos : 0 < BoxesGeneric.ustarAt (protocolData W.CS P N1 k) n
  /-- The planted amplitude `-Theta` at protocol stage `n` is positive. -/
  seedAmp_pos : 0 < BoxesGeneric.seedAmpAt (protocolData W.CS P N1 k) n

/-- The slot that `BoxSideFacts` holds at every stage in pre-standing. -/
@[expose] def BoxSideSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n → BoxSideFacts W L P εs N1 k n

/-- The slot that at every stage in pre-standing the growth constants chosen from the letters are
adequate and the growth, blend-steer start, steer amplitude, hit gap, steer data and `u*₀` fact
bundles hold. -/
@[expose] def GrowthBoxSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n →
      GrowthAdequate.Adequate (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) W
          (StageAnalysis.HypConsts.ofLetters W L P εs) ∧
        GrowthAdequate.GrowthFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
          (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.InitBSFacts W P N1 k (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
          (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
            (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.SteerPampFacts W P N1 k (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
          (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n (GenStandingOf.boxDev L εs) ∧
        GrowthAdequate.HitsGap L εs W P N1 k (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.SteerDataFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
          (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
            (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
          (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n εs (GenStandingOf.boxDev L εs) ∧
        GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs)

/-- In pre-standing with `BoxSideFacts`, the blend and steer constants chosen from the letters
satisfy `BoxesGeneric.LeafFacts` at stage `n`. -/
theorem leafFacts_of {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n)
    (hb : BoxSideFacts W L P εs N1 k n) :
    BoxesGeneric.LeafFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
      (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
        (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs)
      (BoxesGeneric.CoreConsts.ofLetters W L) εs n := by
  have hε4 : ε ≤ 1 / 4 := (s.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨htilt, hsig, hvarpi, htilt0, htiltS, hLam⟩ := GenDict.scales_of_pre s
  have hdet : (protocolData W.CS P N1 k).th.detLo < 1 := by
    rw [Protocol.protocolData_th]
    show Protocol.thresholdsOfRecord.detLo < 1
    norm_num [Protocol.thresholdsOfRecord]
  have hlen : (protocolData W.CS P N1 k).th.lenLo < 1 / 2 := by
    rw [Protocol.protocolData_th]
    show Protocol.thresholdsOfRecord.lenLo < 1 / 2
    norm_num [Protocol.thresholdsOfRecord]
  have hz2 : (protocolData W.CS P N1 k).th.z2Lo < 1 / 4 := by
    rw [Protocol.protocolData_th]
    show Protocol.thresholdsOfRecord.z2Lo < 1 / 4
    norm_num [Protocol.thresholdsOfRecord]
  exact
    { epsS_nonneg := s.hεs.le
      blend := BoxesGeneric.blendBudget_ofLetters s.hW s.hL s.hDom s.hεs s.hsmall
      steer := BoxesGeneric.steerBudget_ofLetters s.hW s.hP s.hPW s.hsmall
      carry := BoxesGeneric.carryBudget_ofLetters (P := P) s.hW s.hL s.hεs
      steerScale := BoxesGeneric.steerScaleBudget_ofLetters s.hW hε4 s.hεs s.hsmall _ n
          htilt0 htiltS hLam
      scales :=
        { tilt := htilt
          sig := hsig
          varpi := hvarpi
          ustar_pos := hb.ustar_pos
          seedAmp_pos := hb.seedAmp_pos
          sStar_pos := htilt 0 (Nat.zero_le n) }
      strictB := BoxesGeneric.blendStrict_ofLetters s.hW s.hL s.hDom s.hPW s.hP s.hε s.hεs s.hsmall
      strictS := BoxesGeneric.steerStrict_ofLetters s.hW s.hL s.hDom s.hPW s.hP s.hε
          hε4 s.hεs s.hsmall
      insideB := BoxesGeneric.confineInside_ofLetters hdet hlen hz2
      insideS := BoxesGeneric.confineInside_ofLetters hdet hlen hz2 }

/-- The box-side slot and the growth box slot give `GenStandingOf.BoxFactsSlot`. -/
theorem boxFactsSlot_of (hSide : BoxSideSlot) (hGrowth : GrowthBoxSlot) :
    GenStandingOf.BoxFactsSlot := by
  intro W L P ε εs N1 k n s
  obtain ⟨hA, hG, hI, hP, hH, hD, hU⟩ := hGrowth W L P ε εs N1 k n s
  exact ⟨leafFacts_of s (hSide W L P ε εs N1 k n s), hA, hG, hI, hP, hH, hD, hU⟩

end GenBoxSlots
end StageAux
end Skeleton
end AffineCore
