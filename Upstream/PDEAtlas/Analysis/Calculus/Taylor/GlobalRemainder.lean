/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Continuum.Quadrature.PeanoRemainder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor polynomials of a function with a bounded derivative on the line

## Motivation

A function on the line has its derivative of order `m + 1` bounded by `C` everywhere. How far is
it from its Taylor polynomial of degree `m` at a point `a`, on both sides of `a`?

## The idea

Taylor's formula with the integral remainder gives, for `a ≤ x`,
`f(x) - T_m(x) = ∫ₐˣ (x - t)ᵐ/m! f⁽ᵐ⁺¹⁾(t) dt`, and the integral of `(x - t)ᵐ/m!` over `[a, x]` is
`(x - a)ᵐ⁺¹/(m + 1)!`. For `x < a` the same is applied to `t ↦ f(-t)`.

## Main results

* `abs_sub_taylor_le_of_abs_iteratedDeriv_le` (all functions of class `C^(m+1)` on the line with
  `|f⁽ᵐ⁺¹⁾| ≤ C`, all `a`, `x`): `|f(x) - T_m(x)| ≤ C |x - a|^(m+1)/(m + 1)!`.

## Relations

Uses `CAS.Continuum.integral_pow_mul_iteratedDerivWithin_succ` and `hasDerivAt_taylorChain` of
`PeanoRemainder`. Mathlib's `taylor_mean_remainder_bound` is the one-sided statement on an
interval, with `m!` in place of `(m + 1)!`.
`PDE.Analysis.SpecialFunctions.abs_sphericalBesselJ_sub_taylor_le` applies the theorem to the
spherical Bessel functions.

## What stays open

Functions with values in a normed space, and a bound of the derivative on an interval around
`a` only.
-/

@[expose] public section

open Set
open scoped Nat

namespace PDE.Analysis

/-- Taylor's bound to the right of the centre. -/
private theorem abs_sub_taylor_le_of_le {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    {C : ℝ} (hC : ∀ t, |iteratedDeriv (m + 1) f t| ≤ C) {a x : ℝ} (hax : a ≤ x) :
    |f x - ∑ i ∈ Finset.range (m + 1), iteratedDeriv i f a * (x - a) ^ i / i !| ≤
      C * (x - a) ^ (m + 1) / (m + 1)! := by
  have h := CAS.Continuum.integral_pow_mul_iteratedDerivWithin_succ (f := f) (s := univ) hax
    (subset_univ _) uniqueDiffOn_univ m hf.contDiffOn
  simp only [iteratedDerivWithin_univ] at h
  rw [← h]
  have hD : Continuous (iteratedDeriv (m + 1) f) := hf.continuous_iteratedDeriv (m + 1) le_rfl
  have hk : Continuous fun t : ℝ ↦ (x - t) ^ m / (m ! : ℝ) := by fun_prop
  -- The integral of the kernel.
  have hker : ∫ t in a..x, (x - t) ^ m / (m ! : ℝ) = (x - a) ^ (m + 1) / (m + 1)! := by
    have hd : ∀ t ∈ uIcc a x, HasDerivAt (fun t ↦ -CAS.Continuum.taylorChain x (m + 1) 0 t)
        ((x - t) ^ m / (m ! : ℝ)) t := fun t _ ↦ by
      have h1 := (CAS.Continuum.hasDerivAt_taylorChain x (m + 1) 0 t).neg
      rw [CAS.Continuum.taylorChain_of_le x (show 0 + 1 ≤ m + 1 by omega)] at h1
      convert h1 using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hk.intervalIntegrable a x),
      CAS.Continuum.taylorChain_zero, CAS.Continuum.taylorChain_zero]
    simp
  calc |∫ t in a..x, (x - t) ^ m / (m ! : ℝ) * iteratedDeriv (m + 1) f t|
      ≤ ∫ t in a..x, |(x - t) ^ m / (m ! : ℝ) * iteratedDeriv (m + 1) f t| :=
        intervalIntegral.abs_integral_le_integral_abs hax
    _ ≤ ∫ t in a..x, (x - t) ^ m / (m ! : ℝ) * C := by
        refine intervalIntegral.integral_mono_on hax ((hk.mul hD).abs.intervalIntegrable a x)
          ((hk.mul continuous_const).intervalIntegrable a x) fun t ht ↦ ?_
        have h0 : 0 ≤ (x - t) ^ m / (m ! : ℝ) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m) (by positivity)
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hC t) h0
    _ = C * (x - a) ^ (m + 1) / (m + 1)! := by
        rw [intervalIntegral.integral_mul_const, hker]
        ring

/-- **Taylor's theorem with a bound of the next derivative on the line.** Let `f` be of class
`C^(m+1)` on `ℝ` with `|f⁽ᵐ⁺¹⁾| ≤ C` everywhere. Then for all `a` and `x`, on either side of `a`,
`|f(x) - ∑_{i ≤ m} f⁽ⁱ⁾(a) (x - a)ⁱ/i!| ≤ C |x - a|^(m+1)/(m + 1)!`. -/
theorem abs_sub_taylor_le_of_abs_iteratedDeriv_le {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {C : ℝ} (hC : ∀ t, |iteratedDeriv (m + 1) f t| ≤ C)
    (a x : ℝ) :
    |f x - ∑ i ∈ Finset.range (m + 1), iteratedDeriv i f a * (x - a) ^ i / i !| ≤
      C * |x - a| ^ (m + 1) / (m + 1)! := by
  rcases le_total a x with hax | hxa
  · rw [abs_of_nonneg (sub_nonneg.mpr hax)]
    exact abs_sub_taylor_le_of_le hf hC hax
  · -- reflect: `g t = f (-t)` to the right of `-a`
    have hg : ContDiff ℝ (m + 1 : ℕ) fun t ↦ f (-t) := hf.comp contDiff_neg
    have hCg : ∀ t, |iteratedDeriv (m + 1) (fun t ↦ f (-t)) t| ≤ C := fun t ↦ by
      rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
      exact hC (-t)
    have h := abs_sub_taylor_le_of_le hg hCg (neg_le_neg hxa)
    rw [neg_neg, show -x - -a = a - x by ring] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub]
    refine le_of_eq_of_le ?_ h
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul, show x - a = -1 * (a - x) by ring, mul_pow]
    ring

end PDE.Analysis
