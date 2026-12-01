/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.GrowthSlots
import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsOfLetters
public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.GenDict
import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.GenSlots
public import AffineCore.Skeleton.Framework.StageAux.GenBoxSlots
import AffineCore.Skeleton.Framework.IndexFacts
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToB
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
# The growth slots of a generic stage

`GrowthPlantingSlot` is the slot that at every stage in pre-standing the growth fact bundle
`GrowthFactsB` holds for the constants chosen from the letters, with the companion facts. With the
planting standing (`preStanding_of_pre`, `subStanding_of_pre`) it gives the growth box slot
(`growthBoxSlot_of`) and, with the box-side slot, the box facts slot (`boxFactsSlot_of_parts`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenGrowthSlots

open Protocol Protocol.StageSetup Leaves

/-- The slot that in pre-standing the growth facts `GrowthFactsB` and the companion bundles hold for
the constants chosen from the letters. -/
@[expose] def GrowthPlantingSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n →
      GrowthAdequate.GrowthFactsB W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
          (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.InitBSFactsB W P N1 k (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
          (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
            (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.SteerPampFactsB W P N1 k (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
          (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n (GenStandingOf.boxDev L εs) ∧
        GrowthAdequate.HitsGapB L εs W P N1 k (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n ∧
        GrowthAdequate.SteerDataFactsB W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
          (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
            (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
          (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n εs (GenStandingOf.boxDev L εs) ∧
        GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs)

/-- Pre-standing at stage `n` gives the planting pre-standing `GrowthPlanting.PreStanding` of the
generic leaf data. -/
theorem preStanding_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    GrowthPlanting.PreStanding (GenStandingOf.genLeafData W L P ε εs N1 k n) where
  one_le := s.hn
  hW := s.hW
  hP := s.hP
  hN1 := (Stage1Run.schedule_at_one W P εs N1 k s.hschedF).1
  hεs := s.hεs
  hsmall := s.hsmall
  hCdef := rfl
  hH := s.hH.1
  hschedF := s.hschedF
  sched := GenDict.schedFacts_of_pre s
  hcG := GrowthSlotsOfLetters.adequate_ofLetters s.hW s.hL s.hP s.hPW s.hε s.hεle s.hεs s.hsmall

/-- From the box-side slot, the schedule slot and the letter facts, pre-standing gives the planting
sub-standing `GrowthPlanting.SubStanding`. -/
theorem subStanding_of_pre (hSide : GenBoxSlots.BoxSideSlot) (hS : GenStandingOf.GenSchedSlot)
    (hC : ConstsFactsOfLetters) {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    GrowthPlanting.SubStanding (GenStandingOf.genLeafData W L P ε εs N1 k n) :=
  { one_le := s.hn
    hW := s.hW
    hL := s.hL
    hDom := s.hDom
    hP := s.hP
    hPW := s.hPW
    hε := s.hε
    hεle := s.hεle
    hεs := s.hεs
    hsmall := s.hsmall
    hML := s.ml
    hdev := GenStandingOf.boxDev_pos s.hL s.hεs
    hdev_lt := GenStandingOf.devLtSlot_of W L P ε εs N1 k n s
    hN1 := (Stage1Run.schedule_at_one W P εs N1 k s.hschedF).1
    hL1 := GenStandingOf.logGain_one_ge_of_pre s
    hk := s.hk
    hschedF := s.hschedF
    hCdef := rfl
    hH := s.hH.1
    hExtra := s.hH.2
    hHbelow := s.hHbelow
    sched := (hS W L P ε εs N1 k n s).1 n le_rfl
    schedBelow := fun m hm ↦ (hS W L P ε εs N1 k n s).1 m hm.le
    cpos := hC W L P ε εs s.hW s.hL s.hεs s.hsmall
    once := ⟨GenStandingOf.endSignAt_of_modelLinks s.hL s.hεs s.ml⟩
    idx :=
      Protocol.indexFactsBelow_of_chain _ (GenStandingOf.chain_of s.hH.1 (hS W L P ε εs N1 k n s).2)
    noDefaultBelow := s.noDefaultBelow
    thNonneg := Stage1UpToB.th_nonneg W P N1 k
    boxFacts := GenBoxSlots.leafFacts_of s (hSide W L P ε εs N1 k n s)
    hcG := GrowthSlotsOfLetters.adequate_ofLetters s.hW s.hL s.hP s.hPW s.hε s.hεle s.hεs s.hsmall
    hcBeq := rfl
    hcSeq := rfl
    hKeq := rfl
    hcGeq := rfl
    hdevEq := rfl }

/-- The growth planting slot gives the growth box slot `GenBoxSlots.GrowthBoxSlot`. -/
private theorem growthBoxSlot_of (hPlant : GrowthPlantingSlot) : GenBoxSlots.GrowthBoxSlot := by
  intro W L P ε εs N1 k n s
  have hdev : GrowthSlotsOfLetters.DevRoom W L εs (GenStandingOf.boxDev L εs) :=
    GrowthSlotsOfLetters.devRoom_ofLetters s.hW s.hL s.hDom s.hεs s.hsmall
  obtain ⟨gB, iB, pB, hgB, sdB, hu⟩ := hPlant W L P ε εs N1 k n s
  exact ⟨GrowthSlotsOfLetters.adequate_ofLetters s.hW s.hL s.hP s.hPW s.hε s.hεle s.hεs s.hsmall,
    GrowthAdequate.growthFacts_of_parts
      (GrowthSlotsOfLetters.growthFactsA_ofLetters s.hW s.hL s.hDom s.hεs s.hsmall N1 k n) gB,
    GrowthAdequate.initBSFacts_of_parts
      (GrowthSlotsOfLetters.initBSFactsA_ofLetters s.hW s.hL s.hDom s.hP s.hPW s.hε
        s.hεle s.hεs s.hsmall
        N1 k n) iB,
    GrowthAdequate.steerPampFacts_of_parts
      (GrowthSlotsOfLetters.steerPampA_ofLetters s.hW s.hL s.hε s.hεle s.hεs s.hsmall s.hDom N1 k n
        (GenStandingOf.boxDev L εs)) pB,
    GrowthAdequate.hitsGap_of_parts
      (GrowthSlotsOfLetters.hitsGapA_ofLetters s.hW s.hL s.hεle s.hεs s.hsmall s.hDom N1 k n) hgB,
    GrowthAdequate.steerDataFacts_of_parts
      (GrowthSlotsOfLetters.steerDataFactsA_ofLetters s.hL s.hεle s.hεs s.hsmall hdev N1 k n) sdB,
    hu⟩

/-- The box-side slot and the growth planting slot give the box facts slot. -/
theorem boxFactsSlot_of_parts (hSide : GenBoxSlots.BoxSideSlot) (hPlant : GrowthPlantingSlot) :
    GenStandingOf.BoxFactsSlot :=
  GenBoxSlots.boxFactsSlot_of hSide (growthBoxSlot_of hPlant)

end GenGrowthSlots
end StageAux
end Skeleton
end AffineCore
