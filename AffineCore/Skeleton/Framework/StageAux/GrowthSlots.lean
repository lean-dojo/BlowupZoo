/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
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
# Assembling the fact bundles from their halves

Each fact bundle of `GrowthAdequate` is the conjunction of a letter-side half `A` and a stage-side
half `B`. These constructors build the bundle from the two halves.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthAdequate

open BoxesGrowth

/-- `GrowthFacts` from `GrowthFactsA` and `GrowthFactsB`. -/
theorem growthFacts_of_parts {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {C : StageAnalysis.HypConsts} {cG : GrowthBoxConsts} {j : ℕ}
    (hA : GrowthFactsA W P N1 k C cG j) (hB : GrowthFactsB W P N1 k C cG j) :
      GrowthFacts W P N1 k C cG j :=
  ⟨hA, hB⟩

/-- `InitBSFacts` from `InitBSFactsA` and `InitBSFactsB`. -/
theorem initBSFacts_of_parts {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {cG : GrowthBoxConsts} {cB : BoxesGeneric.BlendBoxConsts}
    {cS : BoxesGeneric.SteerBoxConsts} {j : ℕ}
    (hA : InitBSFactsA W P N1 k cG cB cS j) (hB : InitBSFactsB W P N1 k cG cB cS j) :
      InitBSFacts W P N1 k cG cB cS j :=
  ⟨hA, hB⟩

/-- `SteerPampFacts` from `SteerPampFactsA` and `SteerPampFactsB`. -/
theorem steerPampFacts_of_parts {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {cB : BoxesGeneric.BlendBoxConsts} {cS : BoxesGeneric.SteerBoxConsts} {j : ℕ} {δ : ℝ}
    (hA : SteerPampFactsA W P N1 k cB cS j δ) (hB : SteerPampFactsB W P N1 k cB cS j δ) :
      SteerPampFacts W P N1 k cB cS j δ :=
  ⟨hA, hB⟩

/-- `HitsGap` from `HitsGapA` and `HitsGapB`. -/
theorem hitsGap_of_parts {L : StageAnalysis.StageLetters} {εs : ℝ} {W : StageWindows}
    {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {cG : GrowthBoxConsts} {j : ℕ}
    (hA : HitsGapA L εs W P N1 k cG j) (hB : HitsGapB L εs W P N1 k cG j) :
      HitsGap L εs W P N1 k cG j :=
  ⟨hA, hB⟩

/-- `SteerDataFacts` from `SteerDataFactsA` and `SteerDataFactsB`. -/
theorem steerDataFacts_of_parts {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {C : StageAnalysis.HypConsts} {cG : GrowthBoxConsts} {cB : BoxesGeneric.BlendBoxConsts}
    {cS : BoxesGeneric.SteerBoxConsts} {j : ℕ} {εs δ : ℝ}
    (hA : SteerDataFactsA W P N1 k C cG cB cS j εs δ)
    (hB : SteerDataFactsB W P N1 k C cG cB cS j εs δ) : SteerDataFacts W P N1 k C cG cB cS j εs δ :=
  ⟨hA, hB⟩

end GrowthAdequate
end StageAux
end Skeleton
end AffineCore
