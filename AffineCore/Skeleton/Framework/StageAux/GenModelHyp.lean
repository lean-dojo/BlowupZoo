/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.Bridge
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The model hypothesis slot from the steer hypothesis slot

`genModelHypSlot_of`: the steer hypothesis slot `GenSteerHypSlot` gives the model hypothesis slot
`GenModelHypSlot`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenModelHyp

/-- `GenSteerHypSlot` implies `GenModelHypSlot`. -/
theorem genModelHypSlot_of (hH : GenSlots.GenSteerHypSlot) : GenSlots.GenModelHypSlot := by
  intro W L P ε εs N1 k n s lam hlam
  have hhyp := hH _ _ _ _ _ _ _ _ s lam hlam
  have hF := SteerClosedFacts.facts_of_hyp s.hW s.hP s.hsmall s.hschedF s.noDefault hhyp
  refine ⟨s.model lam _ hhyp, ?_, hF.chiOne_pos⟩
  change (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
      ((Protocol.readout W P N1 k).tB (n + 1) -
        (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) =
    1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) := by
    rfl
  rw [htB, hF.tB_eq_tOne]
  field_simp [hF.Gam_pos.ne']
  ring

end GenModelHyp
end StageAux
end Skeleton
end AffineCore
