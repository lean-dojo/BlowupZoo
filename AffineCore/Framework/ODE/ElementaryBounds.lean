/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Elementary bounds

Explicit thresholds beyond which a power is dominated by an exponential: `x ^ n ≤ exp (x / c)` once
`x ≥ 2 (n c)²`, and its logarithmic form `(log y) ^ n ≤ y` once `log y ≥ 2 n²`. The schedule
estimates of the stage skeleton use them to absorb powers of `log N` into powers of `N`. The stage
estimates also use `s / 2 ≤ sin s` on `[0, 1]` (`half_le_sin`), pass inequalities between
continuous functions from `(a, b)` to `[a, b]` (`le_on_Icc_of_Ioo`) and bound `∫_a^b f` by
`C (b - a)` when `|f| ≤ C` on `[a, b]` (`integral_le_of_abs_le_const`).
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace ODE

/-- For `c > 0`, `n ≥ 1` and `x ≥ 2 (n c)²`, the linear bound `x ≤ exp (x / (n c))`, the base case
of `pow_le_exp_div`. -/
private theorem le_exp_div_of_sq_le {c x : ℝ} {n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (hx : 2 * (n * c) ^ 2 ≤ x) :
    x ≤ Real.exp (x / (n * c)) := by
  have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.2 hn) hc
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  set u : ℝ := x / (n * c) with hu
  have hu0 : 0 ≤ u := div_nonneg hx0 hnc.le
  have hxu : x = n * c * u := by rw [hu]; field_simp
  have hule : 2 * (n * c) ≤ u := by nlinarith
  have hquad : 1 + u + u ^ 2 / 2 ≤ Real.exp u := Real.quadratic_le_exp_of_nonneg hu0
  have hsq : n * c * u ≤ u ^ 2 / 2 := by nlinarith
  calc x = n * c * u := hxu
    _ ≤ u ^ 2 / 2 := hsq
    _ ≤ Real.exp u := by linarith

/-- For `c > 0`, `x ≥ 0` and `x ≥ 2 (n c)²`, the power bound `x ^ n ≤ exp (x / c)`. -/
theorem pow_le_exp_div {c x : ℝ} {n : ℕ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx : 2 * (n * c) ^ 2 ≤ x) :
    x ^ n ≤ Real.exp (x / c) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, pow_zero]
    exact Real.one_le_exp (div_nonneg hx0 hc.le)
  · have h1 : x ≤ Real.exp (x / (n * c)) := le_exp_div_of_sq_le hc hn hx
    have h2 : x ^ n ≤ Real.exp (x / (n * c)) ^ n := pow_le_pow_left₀ hx0 h1 n
    have h3 : Real.exp (x / (n * c)) ^ n = Real.exp (x / c) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rwa [h3] at h2

/-- The case `c = 1` of `pow_le_exp_div`: `x ^ n ≤ exp x` once `x ≥ 2 n²`. -/
private theorem pow_le_exp {x : ℝ} {n : ℕ} (hx : 2 * (n : ℝ) ^ 2 ≤ x) : x ^ n ≤ Real.exp x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h := pow_le_exp_div (c := 1) (x := x) (n := n) one_pos hx0 (by simpa using hx)
  rwa [div_one] at h

/-- Logarithmic form: for `y > 0` with `log y ≥ 2 n²`, `(log y) ^ n ≤ y`. -/
theorem log_pow_le_self {y : ℝ} {n : ℕ} (hy : 0 < y) (h : 2 * (n : ℝ) ^ 2 ≤ Real.log y) :
    Real.log y ^ n ≤ y := by
  have := pow_le_exp h
  rwa [Real.exp_log hy] at this

/-- `s / 2 ≤ sin s` for `0 ≤ s ≤ 1`. -/
theorem half_le_sin {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s / 2 ≤ Real.sin s := by
  have h := Real.sin_ge_sub_cube hs0
  have h1 : s * s ≤ 1 := by nlinarith
  have h2 : s ^ 3 ≤ s := by nlinarith
  nlinarith

open Set Filter Topology in
/-- An inequality between two functions continuous on `[a, b]` that holds on `(a, b)` holds on
`[a, b]`. -/
theorem le_on_Icc_of_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Ioo a b, f t ≤ g t) : ∀ t ∈ Icc a b, f t ≤ g t := by
  intro t ht
  have hcl : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
  have hne : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hf' : Tendsto f (𝓝[Ioo a b] t) (𝓝 (f t)) := ((hf t ht).mono Ioo_subset_Icc_self).tendsto
  have hg' : Tendsto g (𝓝[Ioo a b] t) (𝓝 (g t)) := ((hg t ht).mono Ioo_subset_Icc_self).tendsto
  exact le_of_tendsto_of_tendsto hf' hg' (eventually_nhdsWithin_of_forall h)

/-- If `|f t| ≤ C` for `t ∈ [a, b]`, then `∫_a^b f ≤ C (b - a)`. -/
theorem integral_le_of_abs_le_const {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, |f t| ≤ C) : (∫ t in a..b, f t) ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := f) (fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact hf t ⟨ht.1.le, ht.2⟩)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)

end ODE
end AffineCore
