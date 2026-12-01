/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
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
# Clock rates and the sums of Theorem A

The rates and sums in which the time-derivative bounds of Theorem A are written. `rateX` is the
fastest clock rate `Λ_l Γ_l` of stage `l`, `clockQuot` the ratio of two gradient scales, and
`crossSum` and `clockSum` are the series over all later stages that bound the derivatives of a
quantity that keeps changing after its own stage. `unitTwo` is the closed form `(c_unit + c_Q^k)
Π_m^k` into which Lemma 4.18 turns those series.
-/

public section

noncomputable section
open scoped BigOperators

namespace AffineCore

namespace TimeRegularity

/-- The clock rate `Λ_l Γ_l` of the steer phase of stage `l`, the fastest rate of the stage. -/
@[expose] def rateX (Gam Lam : ℕ → ℝ) (l : ℕ) : ℝ := Lam l * Gam l

/-- The weight `ϖ_l` of stage `l` in the steering sums. The first two arguments are not used. -/
@[expose] def steerWeight (_cLam _sStar : ℝ) (varpi : ℕ → ℝ) (l : ℕ) : ℝ := varpi l

/-- The unit `σ_{q-1} Γ_q` of the effective gradient of stage `q`. -/
@[expose] def unitU (sig Gam : ℕ → ℝ) (q : ℕ) : ℝ := sig (q - 1) * Gam q

/-- The ratio `σ_p / σ_{j-1}` of two gradient scales. -/
@[expose] def clockQuot (sig : ℕ → ℝ) (p j : ℕ) : ℝ := sig p / sig (j - 1)

/-- `clockQuot` with the value `1` at `j = p`. -/
@[expose] def clockQuotPlus (sig : ℕ → ℝ) (p j : ℕ) : ℝ := if j = p then 1 else clockQuot sig p j

/-- The tilt of stage `min j k` rescaled by `clockQuot` to the clock of stage `j`. -/
@[expose] def sHat (s sig : ℕ → ℝ) (k j : ℕ) : ℝ := s (min j k) * clockQuot sig (min j k - 1) j

/-- The term `λ*_l X_l^k` of the steering sum for stages `l ≥ 1`. -/
@[expose]
def crossTerm (lamStar X : ℕ → ℝ) (k l : ℕ) : ℝ := if 1 ≤ l then lamStar l * X l ^ k else 0

/-- The steering sum `∑_{l ≥ 1} λ*_l X_l^k` over all stages. -/
@[expose] def crossSum (lamStar X : ℕ → ℝ) (k : ℕ) : ℝ := ∑' l : ℕ, crossTerm lamStar X k l

/-- The steering sum of order `k` converges. -/
@[expose]
def CrossSummable (lamStar X : ℕ → ℝ) (k : ℕ) : Prop := Summable fun l : ℕ ↦ crossTerm lamStar X k l

/-- The term `(σ_i / σ_{l-1}) X_l^k` of the clock sum for stages `l > i`. -/
@[expose] def clockTerm (sig X : ℕ → ℝ) (i k l : ℕ) : ℝ :=
  if i + 1 ≤ l then clockQuot sig i l * X l ^ k else 0

/-- The clock sum `∑_{l > i} (σ_i / σ_{l-1}) X_l^k` over the stages after `i`. -/
@[expose] def clockSum (sig X : ℕ → ℝ) (i k : ℕ) : ℝ := ∑' l : ℕ, clockTerm sig X i k l

/-- The clock sum of order `k` from stage `i` converges. -/
@[expose]
def ClockSummable (sig X : ℕ → ℝ) (i k : ℕ) : Prop := Summable fun l : ℕ ↦ clockTerm sig X i k l

/-- The closed bound `(c_unit + c_Q^k) Π_m^k` for clock sums of order `k` at stage `m`. -/
@[expose] def unitTwo (cU cQ : ℝ) (Pi : ℕ → ℝ) (m k : ℕ) : ℝ := (cU + cQ ^ k) * Pi m ^ k

end TimeRegularity

end AffineCore
