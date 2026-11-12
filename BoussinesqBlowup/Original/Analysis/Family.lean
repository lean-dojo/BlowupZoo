/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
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
# Continuous families of smooth functions

`SmoothFam P S f` says that `f p` is smooth on `S` for each parameter `p ∈ P` and that every
iterated partial derivative of `f p` at `x` is jointly continuous in `(p, x)`. The tower layers are
families of this kind in time, and `BoussinesqBlowup.Analysis.FamilyN` refines the notion to
`C^n` dependence on the parameter.
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- A family `f p` of functions on `S ⊆ ℝ²` that are smooth for each `p ∈ P`, with every iterated
partial derivative jointly continuous in the parameter and the point. -/
structure SmoothFam {α : Type*} [TopologicalSpace α] (P : Set α) (S : Set R2)
    (f : α → R2 → ℝ) : Prop where
  /-- Each member `f p` is smooth on `S`. -/
  smooth : ∀ p ∈ P, ContDiffOn ℝ ∞ (f p) S
  /-- Each iterated partial derivative is continuous in `(p, x)` on `P × S`. -/
  joint : ∀ w : List (Fin 2),
    ContinuousOn (fun q : α × R2 ↦ iteratedPartialDeriv w (f q.1) q.2) (P ×ˢ S)

end Evolution
end BoussinesqBlowup
