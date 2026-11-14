/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05StandingSlots
public import AffineCore.Skeleton.Leaves.R05Standing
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
# The growth planting slot

We prove `GrowthPlantingSlotRec`: at every stage in pre-standing the growth facts, the initial facts
of the blend and steer boxes, the steer amplitude facts, the hit gap, the steer data facts and the
`u*₀` facts hold for the box constants built from the letters.
-/

public section

namespace AffineCore.Leaves

/-- Every stage in pre-standing satisfies the growth planting facts. Derived from `BoxSideSlotRec`,
`GenSchedSlotRec`, `ConstsFactsOfLetters` and `GrowthPlantResidualRec`. -/
theorem GrowthPlantingSlotRec.proof (hSide : BoxSideSlotRec) (hS : GenSchedSlotRec)
    (hC : ConstsFactsOfLetters) (hRes : GrowthPlantResidualRec) : GrowthPlantingSlotRec :=
  Skeleton.StageAux.GenGrowthPlanting.growthPlantingSlot_of
    (fun _ _ _ _ _ _ _ _ s ↦ Skeleton.StageAux.GenGrowthSlots.subStanding_of_pre hSide hS hC s) hRes

end AffineCore.Leaves
