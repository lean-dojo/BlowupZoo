/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenSlots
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
# The sign of `Theta` at the landing from the closure

`Theta_tB_neg_of_closure`: under the closure hypotheses of Lemma S at stage `m`, every family
readout with kick in `[0, lamMax]` has negative `Theta` of layer `m` at the end `tB` of its steer.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RootClosed

open Protocol Protocol.StageSetup

/-- Under `StageAnalysis.Closure` at stage `m` with `tOne ≤ tB`, for every kick `lam ∈ [0, lamMax]`
the family readout has `Theta m < 0` at `tB m`. -/
theorem Theta_tB_neg_of_closure {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : StageAnalysis.Closure W L P ε εs N1 k m)
    (hle : (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m),
      (Protocol.familyReadout W P N1 k m lam).Theta m ((Protocol.readout W P N1 k).tB m) < 0 := by
  intro lam hlam
  obtain ⟨-, -, hst⟩ := h lam hlam
  exact (hst _ ⟨hle, le_rfl⟩).2.2.2.2.2.1

end RootClosed
end StageAux
end Skeleton
end AffineCore
