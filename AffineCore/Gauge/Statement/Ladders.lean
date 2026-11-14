/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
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
# Ladder and gauge bounds on time derivatives

The two shapes of derivative bound used by Theorem A. A function is laddered on `[t₁, t₂]`
(`IsLaddered`) when it is smooth there, bounded by `S`, and its `k`-th derivative is at most
`C k` times the ladder sum `∑_{j ≤ l} a j * X j ^ k`. It is `Π`-controlled on `[t₁, T)`
(`IsPiControlled`) when its `k`-th derivative is at most `C k * Π ^ k * S`, so that each time
derivative costs one factor of the gauge `Π`. The constants `C k` form a sequence bounded below by
`1` (`IsConstSeq`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace Ladders

/-- A sequence of constants `C k`, one for each order `k`, all at least `1`. -/
@[expose] def IsConstSeq (C : ℕ → ℝ) : Prop := ∀ k : ℕ, 1 ≤ C k

/-- The ladder sum `∑_{j ≤ l} a j * X j ^ k`, a weighted sum of `k`-th powers of the rungs `X j`. -/
@[expose] def ladderSum (X a : ℕ → ℝ) (l k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (l + 1), a j * X j ^ k

/-- On `[t₁, t₂]` the function `f` is smooth, bounded in norm by `S`, and for `1 ≤ k ≤ n` its
`k`-th derivative within the interval is at most `C k * ladderSum X a l k`. -/
@[expose] def IsLaddered (C : ℕ → ℝ) (n : ℕ) (t₁ t₂ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (S : ℝ) (X a : ℕ → ℝ) (l : ℕ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂, ‖f t‖ ≤ S) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Icc t₁ t₂,
        ‖iteratedDerivWithin k f (Icc t₁ t₂) t‖ ≤ C k * ladderSum X a l k

/-- On `[t₁, T)` the function `f` is smooth and for every `k ≤ n` its `k`-th derivative within the
interval is at most `C k * P ^ k * S`, with `S` a bound on `f` itself and `P` the gauge. -/
@[expose] def IsPiControlled (C : ℕ → ℝ) (n : ℕ) (t₁ T : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (S P : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ico t₁ T) ∧
    ∀ k : ℕ, k ≤ n → ∀ t ∈ Ico t₁ T, ‖iteratedDerivWithin k f (Ico t₁ T) t‖ ≤ C k * P ^ k * S

end Ladders

end AffineCore
