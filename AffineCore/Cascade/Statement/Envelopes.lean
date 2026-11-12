/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
public import AffineCore.Design.Statement.Windows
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
# The rate envelope and the largeness after landing

`cascadeClockEnv` is an upper envelope for the rate scale `σ_j` of stage `j`: `σ₀ = √A₀` for the
base and `√C_Σ N_j^(β/2)` for a layer, the bound that the nesting data put on `σ_j`.
`LargenessAfterLanding` asks `C_W σ̄_{m-1} σ̄_m ≤ ε N_m^β` for every stage `m ≥ 1`, with `σ̄` the
envelope. It is one of the largeness conditions on `N1`, in `Interface.LargenessLetters`.
-/

public section

noncomputable section
open Real Set

namespace AffineCore



namespace Cascade

/-- The envelope of the rate scale of stage `j`: `√A₀` at `j = 0` and `√C_Σ N_j^(β/2)` after. -/
@[expose] def cascadeClockEnv (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 j ^ (beta / 2)

/-- For every stage `m ≥ 1`, `C_W` times the envelopes of stages `m - 1` and `m` is at most
`ε N_m^β`. -/
@[expose] def LargenessAfterLanding (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    W.CW * cascadeClockEnv W P N1 (m - 1) * cascadeClockEnv W P N1 m ≤ ε * N P N1 m ^ beta

end Cascade

end AffineCore
