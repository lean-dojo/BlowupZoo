/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# Elementary inequalities for `exp` and `arcsin`

On `[0, 1]` we prove `exp x ≤ 1 + x + x²`, `exp x ≤ 1 + 2x` and `x ≤ arcsin x`, and two ways of
bounding `arcsin x` by `y`: from `x ≤ sin y`, or from the cubic lower bound `x ≤ y - y³/6`.
-/

public section

noncomputable section

open Real

namespace AffineCore

namespace Numerics

/-- `exp x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`. -/
private theorem exp_le_one_add_add_sq {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound' hx hx1 (n := 3) (by norm_num)
  rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have h3 : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (by linarith)
  nlinarith [h, h3]

/-- `exp x ≤ 1 + 2x` for `0 ≤ x ≤ 1`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := exp_le_one_add_add_sq hx hx1
  nlinarith [h, hx, hx1]

/-- `x ≤ arcsin x` for `0 ≤ x ≤ 1`. -/
theorem self_le_arcsin {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ Real.arcsin x := by
  have h0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.2 hx
  have h := Real.sin_le h0
  rwa [Real.sin_arcsin (by linarith) hx1] at h

/-- `arcsin x ≤ y` when `x ≤ sin y` with `0 ≤ y < π/2`. -/
private theorem arcsin_le_of_le_sin {x y : ℝ} (hy0 : 0 ≤ y) (hy : y < Real.pi / 2)
    (h : x ≤ Real.sin y) : Real.arcsin x ≤ y := by
  rw [Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_pos], hy⟩]
  exact h

/-- `arcsin x ≤ y` when `x ≤ y - y³/6` with `0 ≤ y ≤ 1`. -/
theorem arcsin_le_of_le_poly3 {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : x ≤ y - y ^ 3 / 6) : Real.arcsin x ≤ y := by
  apply arcsin_le_of_le_sin hy0 (by linarith [Real.pi_gt_three])
  exact h.trans (Real.sin_ge_sub_cube hy0)

end Numerics

end AffineCore
