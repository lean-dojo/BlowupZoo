/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Squared clock sizes of a fast growing sequence

`sum_sq_le`: if every clock size is at most `εs ≤ 1/2` times the next, the sum of the squares
`σ_0² + ... + σ_{m-1}²` is at most `4/3` of the last one. It is used to bound the gradient mass of
the old layers by that of the newest one.
-/

public section

open Finset

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClockOldAmps

/-- If `0 ≤ εs ≤ 1/2`, `σ_i ≤ εs σ_{i+1}` and the `σ_i` are nonnegative, then
`Σ_{i < m} σ_i² ≤ (4/3) σ_{m-1}²` for every `m ≥ 1`. -/
theorem sum_sq_le {σ : ℕ → ℝ} {εs : ℝ} (hε0 : 0 ≤ εs) (hε : εs ≤ 1 / 2) :
    ∀ m : ℕ, 1 ≤ m → (∀ i : ℕ, i + 2 ≤ m → σ i ≤ εs * σ (i + 1)) → (∀ i : ℕ, i + 1 ≤ m → 0 ≤ σ i) →
      ∑ i ∈ range m, σ i ^ 2 ≤ (4 / 3) * σ (m - 1) ^ 2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    intro hsep hpos
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
      nlinarith [sq_nonneg (σ 0)]
    · have ih' := ih hn (fun i hi ↦ hsep i (by omega)) (fun i hi ↦ hpos i (by omega))
      rw [sum_range_succ, show n + 1 - 1 = n from rfl]
      have hs : σ (n - 1) ≤ εs * σ n := by
        have := hsep (n - 1) (by omega)
        rwa [show n - 1 + 1 = n by omega] at this
      have hp : 0 ≤ σ (n - 1) := hpos (n - 1) (by omega)
      have hsq : σ (n - 1) ^ 2 ≤ εs ^ 2 * σ n ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hp hs 2
      have hε2 : εs ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (σ n)]

end ClockOldAmps
end StageAux
end Skeleton
end AffineCore
