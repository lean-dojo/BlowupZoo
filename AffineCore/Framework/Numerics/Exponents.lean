/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
# Comparing powers through logarithms

Inequalities between powers of the gauge `Π`, the core radius `ℓ` and the frequency `N`, proved by
taking logarithms. The main one, `mul_log_le_log_div_of_level`, turns `Π ≤ N^(5/Q)` and `120 k ≤ Q`
into `24 k log Π ≤ log N`. The examples at the end are templates of the bracket bounds of
`AffineCore.Cascade.Framework.Brackets`.
-/

public section

noncomputable section

open Real

namespace AffineCore

namespace Numerics

/-- For positive `a` and `b`, `log a ≤ log b` gives `a ≤ b`. -/
theorem le_of_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log a ≤ Real.log b) : a ≤ b :=
  (Real.log_le_log_iff ha hb).1 h

/-- For positive `a`, `log a ≤ 0` gives `a ≤ 1`. -/
theorem le_one_of_log_nonpos {a : ℝ} (ha : 0 < a) (h : Real.log a ≤ 0) : a ≤ 1 := by
  have := le_of_log_le ha one_pos (by rwa [Real.log_one])
  exact this

/-- `ℓ⁻¹ ≤ Π` gives `-log ℓ ≤ log Π`. -/
theorem neg_log_le_log_of_inv_le {l P : ℝ} (hl : 0 < l) (h : l⁻¹ ≤ P) :
    -Real.log l ≤ Real.log P := by
  have := Real.log_le_log (inv_pos.2 hl) h
  rwa [Real.log_inv] at this

/-- From `Π ≤ N^(c/Q)` and `k m ≤ Q`: `k log Π ≤ (c/m) log N`. -/
theorem mul_log_le_of_le_rpow_div {P N Q c m k : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hQ : 0 < Q)
    (hc : 0 ≤ c) (hm : 0 < m) (hk : 0 ≤ k) (h : P ≤ N ^ (c / Q)) (hkQ : k * m ≤ Q) :
    k * Real.log P ≤ c / m * Real.log N := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1 : Real.log P ≤ c / Q * Real.log N :=
    (Real.le_rpow_iff_log_le (by linarith) (by linarith)).1 h
  have h2 : k * Real.log P ≤ k * (c / Q * Real.log N) := mul_le_mul_of_nonneg_left h1 hk
  have h3 : k * (c / Q * Real.log N) ≤ c / m * Real.log N := by
    rw [show k * (c / Q * Real.log N) = (k / Q) * (c * Real.log N) by ring,
      show c / m * Real.log N = (1 / m) * (c * Real.log N) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hQ, show 1 / m * Q = Q / m by ring, le_div_iff₀ hm]
    linarith
  exact h2.trans h3

/-- From `Π ≤ N^(5/Q)` and `120 k ≤ Q`: `24 k log Π ≤ log N`. -/
theorem mul_log_le_log_div_of_level {P N Q k : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N)
    (hQ : 0 < Q) (hk : 0 ≤ k)
    (h : P ≤ N ^ ((5 : ℝ) / Q)) (hkQ : k * 120 ≤ Q) :
    24 * (k * Real.log P) ≤ Real.log N := by
  have := mul_log_le_of_le_rpow_div hP hN hQ (by norm_num) (by norm_num) hk h hkQ
  linarith

section Templates

example {N P l s : ℝ} (hN : 1 < N) (hP : 1 ≤ P) (hl : 0 < l) (hlP : l⁻¹ ≤ P) (hs : 1 ≤ s) :
    P ^ 2 * (P ^ 2 * l⁻¹) * (N * s * (P ^ 5 * N ^ (-(7 : ℝ) / 8)))⁻¹ ≤ N ^ (-(1 : ℝ) / 8) := by
  have h1 := neg_log_le_log_of_inv_le hl hlP
  have h2 := Real.log_nonneg hs
  apply le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

example {N P l : ℝ} (hN : 1 < N) (hP : 1 ≤ P) (hl : 0 < l) (hlP : l⁻¹ ≤ P) :
    P * l⁻¹ * (N * (P ^ 5 * N ^ (-(7 : ℝ) / 8)))⁻¹ ≤ (P ^ 3)⁻¹ * N ^ (-(1 : ℝ) / 8) := by
  have h1 := neg_log_le_log_of_inv_le hl hlP
  apply le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat]
  linarith

example {N P Q : ℝ} (hN : 1 < N) (hP : 1 ≤ P) (hQ : 201 ≤ Q) (hPN : P ≤ N ^ ((5 : ℝ) / Q)) (k : ℕ)
    (hk : (k : ℝ) * 120 ≤ Q) : P ^ (3 * k) ≤ N ^ ((1 : ℝ) / 8) := by
  have h1 := mul_log_le_log_div_of_level hP hN.le (by linarith) (Nat.cast_nonneg k) hPN hk
  apply le_of_log_le (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_pow, Real.log_rpow, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end Templates

end Numerics

end AffineCore
