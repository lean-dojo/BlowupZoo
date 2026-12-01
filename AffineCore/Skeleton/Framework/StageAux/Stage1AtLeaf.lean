/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage1PsiSmooth
public import AffineCore.Skeleton.Framework.StageAux.Stage2Slots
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
# First-stage statements at a leaf datum

We package the closed first-stage statements: the conclusions slot, Proposition 4.12, Lemma 4.11 for
the first stage and the growth of the second stage, in closed form and evaluated at a leaf datum in
standing.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1AtLeaf

/-- The conclusions slot of the first stage. -/
private theorem conclusionsSlot : Stage1Closed.ConclusionsSlot :=
  Stage1Slots.conclusionsSlot_of Stage2Slots.secondStageTimesSlot_of_standing

/-- Proposition 4.12 in closed form. -/
theorem firstLandingStatement : StageAnalysis.FirstLandingStatement :=
  Stage1ClosedB.firstLandingStatement_of_slots conclusionsSlot
    Stage2Letters.secondStageSlot_of_standing Stage2Letters.holdMassSlot_of_standing
    (Stage1PsiSmooth.firstLandingAngleStatement_of_slots conclusionsSlot
      (Stage1Slots.secondStageAngleHyp_of_slots Stage2Slots.secondStageExistsSlot_of_standing
        Stage2Slots.secondStageTimesSlot_of_standing))

/-- Lemma 4.11 for the first stage in closed form. -/
theorem firstKickChoiceStatement : StageAnalysis.FirstKickChoiceStatement :=
  Stage1ClosedB.firstKickChoiceStatement_of_slot conclusionsSlot

/-- The growth proposition of the second stage in closed form. -/
private theorem prop_stage2_growth_closed_term : StageAnalysis.SecondStageGrowthStatement :=
  Stage1ClosedB.secondStageGrowthStatement_of_slots conclusionsSlot
    Stage2Letters.secondStageSlot_of_standing

/-- In standing, the growth proposition of the second stage holds for the readout. -/
theorem secondStageGrowth_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    StageAnalysis.SecondStageGrowth d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) :=
  prop_stage2_growth_closed_term d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP
    hst.hPW hst.hε hst.hεle hst.hεs hst.hsmall hst.hk (hst.noDefaultBelow 0 hst.one_le) hst.hschedF

/-- In standing, Proposition 4.12 holds for the readout. -/
theorem firstLanding_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    StageAnalysis.FirstLanding d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.readout d.W d.P d.N1 d.k) :=
  firstLandingStatement d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
    hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk (hst.noDefaultBelow 0 hst.one_le) hst.hschedF

/-- In standing, Lemma 4.11 for the first stage holds for the readout. -/
theorem firstKickChoice_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    StageAnalysis.FirstKickChoice d.W d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) :=
  firstKickChoiceStatement d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
    hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk (hst.noDefaultBelow 0 hst.one_le) hst.hschedF

end Stage1AtLeaf
end StageAux
end Skeleton
end AffineCore
