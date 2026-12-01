/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
# Solutions, flows, hitting times and least roots

The ordinary differential equation vocabulary of the stage protocol, for a time dependent vector
field `v` on a normed space and a set `U` of allowed states. `SolvesOn` says a curve solves
the equation on `[a, b]` inside `U`, `Solvable` says a solution from a given initial state reaches
time `t`, and `flow` picks one, falling back to the initial state otherwise. `hitTime` and
`leastRoot` are the first time a quantity reaches a level and the least zero of a function on an
interval, each with a default value when there is none.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace ODE

/-- The curve `x` solves `x' = v t x` on `[a, b]` inside `U`: it is continuous on `[a, b]`,
differentiable with derivative `v t (x t)` on `(a, b)`, and stays in `U` on `[a, b]`. -/
structure SolvesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E → E) (U : Set E)
    (a b : ℝ) (x : ℝ → E) : Prop where
  /-- Continuity on the closed interval. -/
  cont : ContinuousOn x (Icc a b)
  /-- The equation `x' = v t (x t)` at every interior time. -/
  derivAt : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t
  /-- The curve stays in the allowed set `U`. -/
  mem : ∀ t ∈ Icc a b, x t ∈ U

/-- The equation `x' = v t x` has a solution in `U` on `[t0, t]` starting from `x0` at `t0`, with
`t0 ≤ t`. -/
@[expose]
def Solvable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E → E) (U : Set E)
    (t0 : ℝ) (x0 : E) (t : ℝ) : Prop :=
  t0 ≤ t ∧ ∃ x : ℝ → E, SolvesOn v U t0 t x ∧ x t0 = x0

open Classical in
/-- The value at time `t` of a chosen solution in `U` from `x0` at `t0` on `[t0, t]`, or `x0` when
there is no such solution. -/
@[expose]
def flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E → E) (U : Set E) (t0 : ℝ)
    (x0 : E) (t : ℝ) : E :=
  if h : Solvable v U t0 x0 t then h.2.choose t else x0

open Classical in
/-- The infimum of the times `t ∈ [a, b]` with `c ≤ P t`, which is the first time `P` reaches the
level `c` when `P` is continuous, or `b` when there is no such time. -/
@[expose] def hitTime (P : ℝ → ℝ) (c a b : ℝ) : ℝ :=
  if ∃ t ∈ Icc a b, c ≤ P t then sInf {t ∈ Icc a b | c ≤ P t} else b

open Classical in
/-- The infimum of the zeros of `g` in `[lo, hi]`, which is the least zero when `g` is continuous,
or `lo` when `g` has no zero in the interval. -/
@[expose] def leastRoot (g : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  if ∃ l ∈ Icc lo hi, g l = 0 then sInf {l ∈ Icc lo hi | g l = 0} else lo

end ODE
end AffineCore
