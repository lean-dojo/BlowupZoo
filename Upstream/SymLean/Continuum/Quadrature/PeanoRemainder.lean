/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.PanelRule
public import CAS.Continuum.Quadrature.PeanoKernel

/-!
# Peano's remainder for a quadrature rule

## Motivation

A rule integrates every polynomial of degree at most `m` exactly. What is its error on a function
of class `C^(m+1)`, and when is that error one derivative value times a constant?

## The idea

Taylor's formula with the integral remainder writes `f` on `[a,b]` as its Taylor polynomial at
`a` plus `∫ₐˣ (x-t)ᵐ/m! f⁽ᵐ⁺¹⁾(t) dt`. The rule and the integral agree on the polynomial, so the
error of the rule is the error on the remainder, and that is linear in `f⁽ᵐ⁺¹⁾`:

`∫ₐᵇ f - Q(f) = ∫ₐᵇ K(t) f⁽ᵐ⁺¹⁾(t) dt`, with
`K(t) = (b-t)ᵐ⁺¹/(m+1)! - Q(x ↦ max(x-t,0)ᵐ/m!)`.

`K` is the Peano kernel: the error of the rule on the truncated power. It depends on the rule
only, it is continuous for `m ≥ 1`, and under the affine map from `[0,1]` it scales by
`(b-a)ᵐ⁺¹`. Its integral is the error on `xᵐ⁺¹/(m+1)!`, a number read off the moment of
order `m+1`. If `K` has one sign, the error is at most `|∫K|` times a bound of `f⁽ᵐ⁺¹⁾`, and if
the sign is strict inside the interval, the error is `∫K` times `f⁽ᵐ⁺¹⁾(ξ)` at some interior `ξ`.

Both Taylor formulas come from one identity: `n` integrations by parts against a chain of
kernels `k₀, k₁, …, kₙ`, each the derivative of the one before it.

## Main results

All of these hold for every normalized rule, every `m ≥ 1` and every interval `a < b`.

* `integral_mul_iteratedDerivWithin` (all orders `n`): `n` integrations by parts against a kernel
  chain.
* `integral_pow_mul_iteratedDerivWithin_succ`, `integral_pow_succ_mul_iteratedDerivWithin_succ`
  (all `m`): Taylor's formula with the integral remainder at a point, and its integral over
  `[a,b]`, with derivatives within a set.
* `QuadratureRule.integral_sub_valueOn_eq_integral_peanoKernel` (all rules exact to degree `m`):
  the error is `∫ₐᵇ K f⁽ᵐ⁺¹⁾`.
* `QuadratureRule.integral_peanoKernel` (all rules): the integral of the kernel is
  `(b-a)ᵐ⁺² (1/(m+2) - moment (m+1))/(m+1)!`.
* `QuadratureRule.norm_integral_sub_valueOn_le_of_peanoKernel` (all rules with a one-signed
  kernel on `[0,1]`): the error bound with the constant `|moment (m+1) - 1/(m+2)|/(m+1)!`.
* `PanelRule.ofPeanoKernel` (construction): such a rule is a `PanelRule (m+1)`, so the composite
  rule, the planner and the adaptive search of `PanelRule` apply to it.
* `exists_mem_Ioo_integral_mul_eq` (all continuous kernels of strict sign): the weighted mean
  value theorem, with the point in the open interval.
* `QuadratureRule.exists_integral_sub_valueOn_eq` (all rules with a kernel of strict sign on
  `(0,1)`): the error is `∫K` times `f⁽ᵐ⁺¹⁾(ξ)` for some `ξ` in `(a,b)`.

## Relations

`integral_mul_iteratedDerivWithin` is the general form of
`integral_mul_iteratedDerivWithin_four` and `integral_mul_iteratedDerivWithin_two` of
`PeanoKernel`, which are its cases `n = 4` and `n = 2`. `PeanoKernel` says that the general
construction of the kernel is not formalized there and that each rule writes its kernel down; this
module is that construction. The bound uses `norm_integral_mul_le_of_nonpos` and
`norm_integral_mul_le_of_nonneg` of `PeanoKernel`. `NewtonCotesSeven` applies the module to the
seven-point Newton-Cotes rule, where `m = 7`.

## What stays open

The kernel is continuous only for `m ≥ 1`, and the module assumes it. A rule that is exact for
constants only (`m = 0`) has a kernel with jumps and is not covered. The kernels of Simpson's
rule, of the trapezoidal rule and of the two-point Gauss-Legendre rule in `SimpsonPeano`,
`SecondOrder` and `GaussLegendrePeano` are written by hand; that they equal `peanoKernel` is not
proved here.

## References

* Giuseppe Peano, "Resto nelle formule di quadratura, espresso con un integrale definito",
  *Atti della Reale Accademia dei Lincei, Rendiconti, Classe di scienze fisiche, matematiche e
  naturali*, series 5, 22, first semester (1913), pp. 562-569,
  <https://archive.org/details/rendiconti-lincei_1913-05-04_22_part-1/page/n33/mode/1up>.
* Philip J. Davis and Philip Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic
  Press, Orlando, 1984, <https://doi.org/10.1016/C2013-0-10566-1>. Section 4.3, Peano's theorem
  and the kernels of the Newton-Cotes rules.
-/

@[expose] public section

open MeasureTheory Set

namespace CAS.Continuum

/-! ### Integration by parts against a kernel chain -/

/-- **`n` integrations by parts.** Let `k 0, k 1, …, k n` be functions on `ℝ` with
`(k i)' = k (i+1)` for `i < n`, and let `f` be of class `Cⁿ` on a set `s` that contains `[a,b]`.
Then `∫ₐᵇ k₀ f⁽ⁿ⁾` is the alternating sum of the boundary terms `kᵢ f⁽ⁿ⁻¹⁻ⁱ⁾` plus
`(-1)ⁿ ∫ₐᵇ kₙ f`. Derivatives are taken within `s`. The proof is an induction on `n` that moves
one derivative at a time with Mathlib's integration by parts. -/
theorem integral_mul_iteratedDerivWithin
    {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s)
    (hunique : UniqueDiffOn ℝ s) (n : ℕ) (hf : ContDiffOn ℝ n f s) (k : ℕ → ℝ → ℝ)
    (hk : ∀ i < n, ∀ x, HasDerivAt (k i) (k (i + 1) x) x)
    (hkn : IntervalIntegrable (k n) volume a b) :
    ∫ x in a..b, k 0 x * iteratedDerivWithin n f s x =
      ∑ i ∈ Finset.range n, (-1) ^ i *
          (k i b * iteratedDerivWithin (n - 1 - i) f s b -
            k i a * iteratedDerivWithin (n - 1 - i) f s a) +
        (-1) ^ n * ∫ x in a..b, k n x * f x := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hsub' : uIcc a b ⊆ s := (uIcc_of_le hab).trans_subset hsub
    -- The second kernel is integrable: it is the last one, or it is differentiable.
    have hk1 : IntervalIntegrable (k 1) volume a b := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hkn
      · exact (continuous_iff_continuousAt.mpr fun x ↦
          (hk 1 (by omega) x).continuousAt).intervalIntegrable a b
    -- One integration by parts moves a derivative from `f` to the kernel.
    have hparts : ∫ x in a..b, k 0 x * iteratedDerivWithin (n + 1) f s x =
        k 0 b * iteratedDerivWithin n f s b - k 0 a * iteratedDerivWithin n f s a -
          ∫ x in a..b, k 1 x * iteratedDerivWithin n f s x := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (fun x _ ↦ (hk 0 (by omega) x).hasDerivWithinAt) (fun x hx ↦ ?_) hk1
        ((hf.continuousOn_iteratedDerivWithin le_rfl hunique).mono hsub').intervalIntegrable
      rw [iteratedDerivWithin_succ]
      exact ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self)
        hunique) x (hsub' hx)).hasDerivWithinAt.mono hsub'
    have hsum : ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) *
          (k (i + 1) b * iteratedDerivWithin (n + 1 - 1 - (i + 1)) f s b -
            k (i + 1) a * iteratedDerivWithin (n + 1 - 1 - (i + 1)) f s a) =
        -∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
          (k (i + 1) b * iteratedDerivWithin (n - 1 - i) f s b -
            k (i + 1) a * iteratedDerivWithin (n - 1 - i) f s a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
      ring
    rw [hparts, ih (hf.of_le (by exact_mod_cast n.le_succ)) (fun i ↦ k (i + 1))
      (fun i hi x ↦ hk (i + 1) (by omega) x) hkn, Finset.sum_range_succ', hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    ring

/-! ### The kernels of Taylor's formula -/

/-- The kernel chain of Taylor's formula at the point `c`, of degree `N`:
`taylorChain c N i t = (-1)ⁱ (c-t)ᴺ⁻ⁱ/(N-i)!` for `i ≤ N`, and `0` after that. Each one is the
derivative of the one before it (`hasDerivAt_taylorChain`). -/
noncomputable def taylorChain (c : ℝ) (N i : ℕ) (t : ℝ) : ℝ :=
  if i ≤ N then (-1) ^ i * (c - t) ^ (N - i) / (N - i).factorial else 0

/-- The first kernel of the chain is `(c-t)ᴺ/N!`. -/
theorem taylorChain_zero (c : ℝ) (N : ℕ) (t : ℝ) :
    taylorChain c N 0 t = (c - t) ^ N / N.factorial := by
  simp [taylorChain]

/-- The kernels of the chain up to index `N`. -/
theorem taylorChain_of_le (c : ℝ) {N i : ℕ} (h : i ≤ N) (t : ℝ) :
    taylorChain c N i t = (-1) ^ i * (c - t) ^ (N - i) / (N - i).factorial := by
  simp only [taylorChain, h, ite_true]

/-- The chain is zero after index `N`. -/
theorem taylorChain_of_lt (c : ℝ) {N i : ℕ} (h : N < i) (t : ℝ) : taylorChain c N i t = 0 := by
  simp only [taylorChain, Nat.not_le.mpr h, ite_false]

/-- Each kernel of the Taylor chain has the next one as its derivative, at every point. -/
theorem hasDerivAt_taylorChain (c : ℝ) (N i : ℕ) (t : ℝ) :
    HasDerivAt (taylorChain c N i) (taylorChain c N (i + 1) t) t := by
  rcases lt_trichotomy i N with hi | rfl | hi
  · obtain ⟨q, hq⟩ : ∃ q, N - i = q + 1 := ⟨N - i - 1, by omega⟩
    have hfun : taylorChain c N i =
        fun t ↦ (-1) ^ i * (c - t) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
      funext t
      rw [taylorChain_of_le c hi.le, hq]
    rw [hfun, taylorChain_of_le c (show i + 1 ≤ N from hi), show N - (i + 1) = q by omega]
    have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    convert ((((hasDerivAt_id' t).const_sub c).fun_pow (q + 1)).const_mul
      ((-1 : ℝ) ^ i)).div_const ((q + 1).factorial : ℝ) using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [show taylorChain c i i = fun _ ↦ (-1) ^ i from
        funext fun t ↦ by simp [taylorChain_of_le c le_rfl],
      taylorChain_of_lt c (Nat.lt_succ_self i)]
    exact hasDerivAt_const t _
  · rw [show taylorChain c N i = fun _ ↦ 0 from funext fun t ↦ taylorChain_of_lt c hi t,
      taylorChain_of_lt c (Nat.lt_succ_of_lt hi)]
    exact hasDerivAt_const t _

/-- The kernels of the Taylor chain are continuous. -/
theorem continuous_taylorChain (c : ℝ) (N i : ℕ) : Continuous (taylorChain c N i) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_taylorChain c N i t).continuousAt

/-- **Taylor's formula with the integral remainder, within a set.** For `f` of class `Cᵐ⁺¹` on a
set `s` that contains `[a,x]`, the remainder `∫ₐˣ (x-t)ᵐ/m! f⁽ᵐ⁺¹⁾(t) dt` is `f x` minus the
Taylor polynomial of degree `m` at `a`. Derivatives are taken within `s`, so the same `s` serves
every point `x`. This is `integral_mul_iteratedDerivWithin` for the Taylor chain at `x`. -/
theorem integral_pow_mul_iteratedDerivWithin_succ
    {f : ℝ → ℝ} {s : Set ℝ} {a x : ℝ} (hax : a ≤ x) (hsub : Icc a x ⊆ s)
    (hunique : UniqueDiffOn ℝ s) (m : ℕ) (hf : ContDiffOn ℝ (m + 1 : ℕ) f s) :
    ∫ t in a..x, (x - t) ^ m / m.factorial * iteratedDerivWithin (m + 1) f s t =
      f x - ∑ i ∈ Finset.range (m + 1),
        iteratedDerivWithin i f s a * (x - a) ^ i / i.factorial := by
  have h := integral_mul_iteratedDerivWithin hax hsub hunique (m + 1) hf (taylorChain x m)
    (fun i _ t ↦ hasDerivAt_taylorChain x m i t)
    ((continuous_taylorChain x m (m + 1)).intervalIntegrable a x)
  -- At `x` only the last kernel is not zero, and it gives `f x`.
  have hx : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
      (taylorChain x m i x * iteratedDerivWithin (m + 1 - 1 - i) f s x) = f x := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, taylorChain_of_le x le_rfl]
    · have h1 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one, iteratedDerivWithin_zero, ← mul_assoc, h1, one_mul]
    · intro i hi
      rw [taylorChain_of_le x (Finset.mem_range.mp hi).le, sub_self,
        zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))]
      simp
  -- At `a` the kernels give the Taylor polynomial.
  have ha : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
      (taylorChain x m i a * iteratedDerivWithin (m + 1 - 1 - i) f s a) =
      ∑ i ∈ Finset.range (m + 1), iteratedDerivWithin i f s a * (x - a) ^ i / i.factorial := by
    rw [← Finset.sum_range_reflect
      (fun i ↦ iteratedDerivWithin i f s a * (x - a) ^ i / i.factorial)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    rw [taylorChain_of_le x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.add_sub_cancel]
    linear_combination
      (iteratedDerivWithin (m - i) f s a * (x - a) ^ (m - i) / (m - i).factorial) * h1
  simp only [taylorChain_zero, taylorChain_of_lt x (Nat.lt_succ_self m), zero_mul,
    intervalIntegral.integral_zero, mul_zero, add_zero, mul_sub, Finset.sum_sub_distrib, hx,
    ha] at h
  exact h

/-- **The integral of Taylor's formula, within a set.** For `f` of class `Cᵐ⁺¹` on a set `s`
that contains `[a,b]`, `∫ₐᵇ (b-t)ᵐ⁺¹/(m+1)! f⁽ᵐ⁺¹⁾(t) dt` is `∫ₐᵇ f` minus the integral of the
Taylor polynomial of degree `m` at `a`. This is `integral_mul_iteratedDerivWithin` for the
Taylor chain at `b` of degree `m + 1`, whose last kernel is the constant `(-1)ᵐ⁺¹`. -/
theorem integral_pow_succ_mul_iteratedDerivWithin_succ
    {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s)
    (hunique : UniqueDiffOn ℝ s) (m : ℕ) (hf : ContDiffOn ℝ (m + 1 : ℕ) f s) :
    ∫ t in a..b, (b - t) ^ (m + 1) / (m + 1).factorial * iteratedDerivWithin (m + 1) f s t =
      (∫ t in a..b, f t) - ∑ i ∈ Finset.range (m + 1),
        iteratedDerivWithin i f s a * (b - a) ^ (i + 1) / (i + 1).factorial := by
  have h := integral_mul_iteratedDerivWithin hab hsub hunique (m + 1) hf (taylorChain b (m + 1))
    (fun i _ t ↦ hasDerivAt_taylorChain b (m + 1) i t)
    ((continuous_taylorChain b (m + 1) (m + 1)).intervalIntegrable a b)
  have h1 : ∀ i : ℕ, (-1 : ℝ) ^ i * (-1) ^ i = 1 := fun i ↦ by rw [← mul_pow]; norm_num
  -- At `b` every kernel before the last vanishes.
  have hb : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
      (taylorChain b (m + 1) i b * iteratedDerivWithin (m + 1 - 1 - i) f s b) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    rw [taylorChain_of_le b hi'.le, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hi')]
    simp
  -- At `a` the kernels give the integrated Taylor polynomial.
  have ha : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
      (taylorChain b (m + 1) i a * iteratedDerivWithin (m + 1 - 1 - i) f s a) =
      ∑ i ∈ Finset.range (m + 1),
        iteratedDerivWithin i f s a * (b - a) ^ (i + 1) / (i + 1).factorial := by
    rw [← Finset.sum_range_reflect
      (fun i ↦ iteratedDerivWithin i f s a * (b - a) ^ (i + 1) / (i + 1).factorial)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [taylorChain_of_le b (hi'.trans m.le_succ), Nat.add_sub_cancel,
      show m + 1 - i = m - i + 1 by omega]
    linear_combination (iteratedDerivWithin (m - i) f s a * (b - a) ^ (m - i + 1) /
      (m - i + 1).factorial) * h1 i
  -- The last kernel is the constant `(-1)ᵐ⁺¹`.
  have hlast : (-1 : ℝ) ^ (m + 1) * ∫ t in a..b, taylorChain b (m + 1) (m + 1) t * f t =
      ∫ t in a..b, f t := by
    simp only [taylorChain_of_le b le_rfl, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, intervalIntegral.integral_const_mul, ← mul_assoc, h1,
      one_mul]
  simp only [taylorChain_zero, mul_sub, Finset.sum_sub_distrib, hb, ha, hlast, zero_sub] at h
  linarith

/-! ### A weighted mean value theorem -/

/-- **Weighted mean value theorem.** Let `k` and `g` be continuous on `[a,b]`, `a < b`, and let
`k` be negative on all of `(a,b)` or positive on all of `(a,b)`. Then `∫ₐᵇ k g` is `∫ₐᵇ k` times
the value of `g` at some point of the open interval. If no such point existed, `g` minus the
mean `c = ∫ k g / ∫ k` would keep one sign on `(a,b)`, and so would `k (g - c)`, whose integral
is zero. -/
theorem exists_mem_Ioo_integral_mul_eq {k g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContinuousOn k (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hsign : (∀ t ∈ Ioo a b, k t < 0) ∨ ∀ t ∈ Ioo a b, 0 < k t) :
    ∃ ξ ∈ Ioo a b, ∫ t in a..b, k t * g t = (∫ t in a..b, k t) * g ξ := by
  -- A negative kernel is the negative of a positive one.
  wlog hpos : ∀ t ∈ Ioo a b, 0 < k t generalizing k
  · have hneg : ∀ t ∈ Ioo a b, k t < 0 := hsign.resolve_right hpos
    obtain ⟨ξ, hξ, h⟩ := this (k := fun t ↦ -k t) hk.neg
      (Or.inr fun t ht ↦ neg_pos.mpr (hneg t ht)) fun t ht ↦ neg_pos.mpr (hneg t ht)
    refine ⟨ξ, hξ, ?_⟩
    simp only [neg_mul, intervalIntegral.integral_neg] at h
    linarith
  have hkint : IntervalIntegrable k volume a b := hk.intervalIntegrable_of_Icc hab.le
  have hkg : IntervalIntegrable (fun t ↦ k t * g t) volume a b :=
    (hk.mul hg).intervalIntegrable_of_Icc hab.le
  have hI : 0 < ∫ t in a..b, k t := intervalIntegral.intervalIntegral_pos_of_pos_on hkint hpos hab
  set c : ℝ := (∫ t in a..b, k t * g t) / ∫ t in a..b, k t with hc
  -- `g - c` integrates to zero against `k`.
  have hzero : ∫ t in a..b, k t * (g t - c) = 0 := by
    have hsplit : ∫ t in a..b, k t * (g t - c) =
        (∫ t in a..b, k t * g t) - c * ∫ t in a..b, k t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hkg
        (hkint.const_mul c)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsplit, hc, div_mul_cancel₀ _ hI.ne', sub_self]
  by_contra hne
  push Not at hne
  have hne' : ∀ ξ ∈ Ioo a b, g ξ - c ≠ 0 := fun ξ hξ h0 ↦
    hne ξ hξ (by rw [sub_eq_zero.mp h0, hc, mul_div_cancel₀ _ hI.ne'])
  have hgc : ContinuousOn (fun t ↦ g t - c) (Ioo a b) :=
    (hg.sub continuousOn_const).mono Ioo_subset_Icc_self
  -- So `g - c` has one sign on the open interval.
  have hsgn : (∀ ξ ∈ Ioo a b, 0 < g ξ - c) ∨ ∀ ξ ∈ Ioo a b, g ξ - c < 0 := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := h
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hx hy hgc ⟨hx0, hy0⟩
    exact hne' z hz hz0
  have hint : IntervalIntegrable (fun t ↦ k t * (g t - c)) volume a b :=
    (hk.mul (hg.sub continuousOn_const)).intervalIntegrable_of_Icc hab.le
  rcases hsgn with h | h
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun t ht ↦ mul_pos (hpos t ht) (h t ht)) hab
    linarith
  · have hint' : IntervalIntegrable (fun t ↦ -(k t * (g t - c))) volume a b :=
      (hk.mul (hg.sub continuousOn_const)).neg.intervalIntegrable_of_Icc hab.le
    have := intervalIntegral.intervalIntegral_pos_of_pos_on hint'
      (fun t ht ↦ neg_pos.mpr (mul_neg_of_pos_of_neg (hpos t ht) (h t ht))) hab
    rw [intervalIntegral.integral_neg] at this
    linarith

/-! ### The Peano kernel of a rule -/

namespace QuadratureRule

variable (rule : QuadratureRule)

/-- The value of a rule on `[a,b]` depends only on the values of the function on `[a,b]`. -/
theorem valueOn_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, f x = g x) : rule.valueOn f a b = rule.valueOn g a b := by
  unfold valueOn termsOn
  congr 1
  refine List.map_congr_left fun term hterm ↦ ?_
  have hnode := rule.nodes_mem_unit term hterm
  rw [h _ ⟨by nlinarith [mul_nonneg hnode.1 (sub_nonneg.mpr hab)],
    by nlinarith [mul_le_mul_of_nonneg_right hnode.2 (sub_nonneg.mpr hab)]⟩]

/-- The value of a rule on `[a,b]` is additive in the function. -/
theorem valueOn_add (f g : ℝ → ℝ) (a b : ℝ) :
    rule.valueOn (fun x ↦ f x + g x) a b = rule.valueOn f a b + rule.valueOn g a b := by
  simp only [valueOn_eq_smul_normalizedValue, normalizedValue_add, smul_add]

/-- A constant factor comes out of the value of a rule on `[a,b]`. -/
theorem valueOn_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    rule.valueOn (fun x ↦ c * f x) a b = c * rule.valueOn f a b := by
  simp only [valueOn_eq_smul_normalizedValue, normalizedValue_const_mul, smul_eq_mul]
  ring

/-- The value of a rule on `[a,b]` commutes with finite sums of functions. -/
theorem valueOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ) :
    rule.valueOn (fun x ↦ ∑ i ∈ s, f i x) a b = ∑ i ∈ s, rule.valueOn (f i) a b := by
  simp only [valueOn_eq_smul_normalizedValue, normalizedValue_finset_sum, Finset.smul_sum]

/-- The value of a rule on the monomial `(x-a)ⁱ` over `[a,b]` is `(b-a)ⁱ⁺¹` times its moment of
order `i`. -/
theorem valueOn_sub_pow (a b : ℝ) (i : ℕ) :
    rule.valueOn (fun x ↦ (x - a) ^ i) a b = (b - a) ^ (i + 1) * rule.moment i := by
  rw [valueOn_eq_smul_normalizedValue, moment,
    show (fun x : ℝ ↦ (a + x * (b - a) - a) ^ i) = fun x ↦ (b - a) ^ i * x ^ i from
      funext fun x ↦ by rw [show a + x * (b - a) - a = (b - a) * x by ring, mul_pow],
    normalizedValue_const_mul, smul_eq_mul]
  ring

/-- The Peano kernel of order `m + 1` of a rule on `[a,b]`: the error of the rule on the
truncated power `x ↦ max(x-t,0)ᵐ/m!`, whose integral over `[a,b]` is `(b-t)ᵐ⁺¹/(m+1)!` for `t`
in `[a,b]`. For a rule that is exact to degree `m`, the error on `f` is the integral of this
kernel against `f⁽ᵐ⁺¹⁾` (`integral_sub_valueOn_eq_integral_peanoKernel`). -/
noncomputable def peanoKernel (m : ℕ) (a b t : ℝ) : ℝ :=
  (b - t) ^ (m + 1) / (m + 1).factorial -
    rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b

/-- The kernel on `[0,1]` in terms of the normalized value of the rule. -/
theorem peanoKernel_zero_one (m : ℕ) (u : ℝ) :
    rule.peanoKernel m 0 1 u = (1 - u) ^ (m + 1) / (m + 1).factorial -
      rule.normalizedValue (fun x ↦ (max (x - u) 0) ^ m / m.factorial) := by
  simp [peanoKernel, valueOn_eq_smul_normalizedValue]

/-- **The kernel scales with the interval.** At the point `a + u (b-a)` the kernel on `[a,b]` is
`(b-a)ᵐ⁺¹` times the kernel on `[0,1]` at `u`. So the sign of the kernel is a property of the
rule and not of the interval. -/
theorem peanoKernel_affine (m : ℕ) {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    rule.peanoKernel m a b (a + u * (b - a)) = (b - a) ^ (m + 1) * rule.peanoKernel m 0 1 u := by
  have hfun : (fun x : ℝ ↦ (max (a + x * (b - a) - (a + u * (b - a))) 0) ^ m /
      (m.factorial : ℝ)) = fun x ↦ (b - a) ^ m * ((max (x - u) 0) ^ m / m.factorial) := by
    funext x
    have hmax : max ((x - u) * (b - a)) 0 = max (x - u) 0 * (b - a) := by
      rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hab), zero_mul]
    rw [show a + x * (b - a) - (a + u * (b - a)) = (x - u) * (b - a) by ring, hmax, mul_pow]
    ring
  rw [peanoKernel_zero_one, peanoKernel, valueOn_eq_smul_normalizedValue, hfun,
    normalizedValue_const_mul, smul_eq_mul,
    show b - (a + u * (b - a)) = (b - a) * (1 - u) by ring, mul_pow]
  ring

/-- The kernel on `[a,b]` at `t` is `(b-a)ᵐ⁺¹` times the kernel on `[0,1]` at `(t-a)/(b-a)`. -/
theorem peanoKernel_eq_unit (m : ℕ) {a b : ℝ} (hab : a < b) (t : ℝ) :
    rule.peanoKernel m a b t =
      (b - a) ^ (m + 1) * rule.peanoKernel m 0 1 ((t - a) / (b - a)) := by
  have h := rule.peanoKernel_affine m hab.le ((t - a) / (b - a))
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel] at h

/-- The sum of the truncated powers of a rule on `[a, b]` is continuous in the point `t`. -/
private theorem continuous_weightedSum_truncated (m : ℕ) (a b : ℝ) (terms : List (ℝ × ℝ)) :
    Continuous fun t ↦ weightedSum (terms.map fun term ↦
      ((b - a) * term.1, (max (a + term.2 * (b - a) - t) 0) ^ m / (m.factorial : ℝ))) := by
  induction terms with
  | nil => simpa using continuous_const
  | cons term terms ih =>
    simp only [List.map_cons, weightedSum_cons]
    exact (continuous_const.mul ((((continuous_const.sub continuous_id).max
      continuous_const).pow m).div_const _)).add ih

/-- The Peano kernel is continuous in `t`. -/
theorem continuous_peanoKernel (m : ℕ) (a b : ℝ) : Continuous (rule.peanoKernel m a b) :=
  ((continuous_const.sub continuous_id).pow (m + 1)).div_const _ |>.sub
    (continuous_weightedSum_truncated m a b rule.terms)

/-- For `m ≥ 1` the truncated power integrates against a continuous `F` over `[a,b]` as the
power does over `[a,x]`: it vanishes after `x`. -/
private theorem integral_truncated_pow_mul {m : ℕ} (hm : m ≠ 0) {a b x : ℝ} (hx : x ∈ Icc a b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) :
    ∫ t in a..b, (max (x - t) 0) ^ m / m.factorial * F t =
      ∫ t in a..x, (x - t) ^ m / m.factorial * F t := by
  have hcont : ContinuousOn (fun t ↦ (max (x - t) 0) ^ m / m.factorial * F t) (Icc a b) :=
    ((((continuous_const.sub continuous_id).max continuous_const).pow m).div_const
      _).continuousOn.mul hF
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hcont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
  have hright : ∫ t in x..b, (max (x - t) 0) ^ m / m.factorial * F t = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := b)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.2] at ht
    simp [max_eq_right (sub_nonpos.mpr ht.1), hm]
  rw [hright, add_zero]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.1] at ht
  simp only [max_eq_left (sub_nonneg.mpr ht.2)]

/-- The rule applied to the Taylor remainders at its nodes is the integral of the rule applied to
the truncated powers: a finite sum moves inside the integral. -/
private theorem weightedSum_integral_eq {m : ℕ} (hm : m ≠ 0) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) (terms : List (ℝ × ℝ))
    (hterms : ∀ term ∈ terms, term.2 ∈ Icc (0 : ℝ) 1) :
    weightedSum (terms.map fun term ↦ ((b - a) * term.1,
        ∫ t in a..a + term.2 * (b - a), (a + term.2 * (b - a) - t) ^ m / m.factorial * F t)) =
      ∫ t in a..b, weightedSum (terms.map fun term ↦
        ((b - a) * term.1, (max (a + term.2 * (b - a) - t) 0) ^ m / (m.factorial : ℝ))) *
          F t := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
    have hunit := hterms term List.mem_cons_self
    have hnode : a + term.2 * (b - a) ∈ Icc a b :=
      ⟨by nlinarith [mul_nonneg hunit.1 (sub_nonneg.mpr hab)],
        by nlinarith [mul_le_mul_of_nonneg_right hunit.2 (sub_nonneg.mpr hab)]⟩
    have hhead : IntervalIntegrable (fun t ↦ (b - a) * term.1 *
        ((max (a + term.2 * (b - a) - t) 0) ^ m / (m.factorial : ℝ) * F t)) volume a b :=
      (continuousOn_const.mul (((((continuous_const.sub continuous_id).max
        continuous_const).pow m).div_const _).continuousOn.mul
          hF)).intervalIntegrable_of_Icc hab
    have htail : IntervalIntegrable (fun t ↦ weightedSum (terms.map fun term ↦
        ((b - a) * term.1, (max (a + term.2 * (b - a) - t) 0) ^ m / (m.factorial : ℝ))) * F t)
        volume a b :=
      ((continuous_weightedSum_truncated m a b terms).continuousOn.mul
        hF).intervalIntegrable_of_Icc hab
    simp only [List.map_cons, weightedSum_cons]
    rw [ih fun term h ↦ hterms term (List.mem_cons_of_mem _ h),
      ← integral_truncated_pow_mul hm hnode hF, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hhead htail]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- **Peano's remainder.** Let the rule be exact to degree `m ≥ 1` and let `f` be of class
`Cᵐ⁺¹` on `[a,b]`, `a < b`. Then the error of the rule on `[a,b]` is the integral of its Peano
kernel against `f⁽ᵐ⁺¹⁾`. So the error is a linear functional of the derivative of order `m + 1`
alone, and every bound of the error comes from the kernel. The proof writes `f` at each node, and
its integral, by Taylor's formula at `a`. The rule is exact on the Taylor polynomial, and the
remainders are integrals of `f⁽ᵐ⁺¹⁾` against truncated powers. -/
theorem integral_sub_valueOn_eq_integral_peanoKernel {rule : QuadratureRule} {m : ℕ}
    (hm : m ≠ 0) (hexact : rule.ExactUpTo m) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b)) :
    (∫ x in a..b, f x) - rule.valueOn f a b =
      ∫ t in a..b, rule.peanoKernel m a b t * iteratedDerivWithin (m + 1) f (Icc a b) t := by
  have hunique := uniqueDiffOn_Icc hab
  set F := iteratedDerivWithin (m + 1) f (Icc a b) with hFdef
  have hF : ContinuousOn F (Icc a b) := hf.continuousOn_iteratedDerivWithin le_rfl hunique
  -- Taylor's formula at every point of `[a,b]`.
  have hnode : ∀ x ∈ Icc a b, f x = (∫ t in a..x, (x - t) ^ m / m.factorial * F t) +
      ∑ i ∈ Finset.range (m + 1),
        iteratedDerivWithin i f (Icc a b) a / i.factorial * (x - a) ^ i := by
    intro x hx
    have h := integral_pow_mul_iteratedDerivWithin_succ hx.1 (Icc_subset_Icc_right hx.2)
      hunique m hf
    rw [h]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          iteratedDerivWithin i f (Icc a b) a / i.factorial * (x - a) ^ i =
        ∑ i ∈ Finset.range (m + 1),
          iteratedDerivWithin i f (Icc a b) a * (x - a) ^ i / i.factorial :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  -- The rule is exact on the Taylor polynomial.
  have hvalue : rule.valueOn f a b =
      rule.valueOn (fun x ↦ ∫ t in a..x, (x - t) ^ m / m.factorial * F t) a b +
        ∑ i ∈ Finset.range (m + 1),
          iteratedDerivWithin i f (Icc a b) a * (b - a) ^ (i + 1) / (i + 1).factorial := by
    rw [rule.valueOn_congr hab.le hnode, valueOn_add, valueOn_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [valueOn_const_mul, valueOn_sub_pow,
      hexact i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.factorial_succ]
    have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  -- The remainders at the nodes, as one integral against `F`.
  have hrem : rule.valueOn (fun x ↦ ∫ t in a..x, (x - t) ^ m / m.factorial * F t) a b =
      ∫ t in a..b, rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b * F t :=
    weightedSum_integral_eq hm hab.le hF rule.terms rule.nodes_mem_unit
  have hsplit : ∫ t in a..b, rule.peanoKernel m a b t * F t =
      (∫ t in a..b, (b - t) ^ (m + 1) / (m + 1).factorial * F t) -
        ∫ t in a..b, rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b * F t := by
    rw [← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun t _ ↦ by simp only [peanoKernel, sub_mul]
    · exact ((((continuous_const.sub continuous_id).pow (m + 1)).div_const _).continuousOn.mul
        hF).intervalIntegrable_of_Icc hab.le
    · exact ((continuous_weightedSum_truncated m a b rule.terms).continuousOn.mul
        hF).intervalIntegrable_of_Icc hab.le
  rw [hsplit, integral_pow_succ_mul_iteratedDerivWithin_succ hab.le Subset.rfl hunique m hf,
    hvalue, hrem]
  ring

/-- **The integral of the Peano kernel.** For `m ≥ 1` and `a ≤ b` it is
`(b-a)ᵐ⁺² (1/(m+2) - moment (m+1))/(m+1)!`: the error of the rule on `(x-a)ᵐ⁺¹/(m+1)!`. The
first term of the kernel integrates to `(b-a)ᵐ⁺²/(m+2)!`, and the truncated powers integrate to
the powers `(x-a)ᵐ⁺¹/(m+1)!` at the nodes. -/
theorem integral_peanoKernel {m : ℕ} (hm : m ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, rule.peanoKernel m a b t =
      (b - a) ^ (m + 2) * (1 / (m + 2 : ℝ) - rule.moment (m + 1)) / (m + 1).factorial := by
  have hm1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hfirst : ∫ t in a..b, (b - t) ^ (m + 1) / ((m + 1).factorial : ℝ) =
      (b - a) ^ (m + 2) / ((m + 2) * (m + 1).factorial) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (m + 1)) b, integral_pow, sub_self,
      zero_pow (by omega)]
    push_cast
    field_simp
    ring
  -- The truncated powers integrate to the powers at the nodes.
  have hsecond : ∫ t in a..b, rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b =
      (b - a) ^ (m + 2) * rule.moment (m + 1) / (m + 1).factorial := by
    have h := weightedSum_integral_eq hm hab (F := fun _ ↦ 1) continuousOn_const rule.terms
      rule.nodes_mem_unit
    simp only [mul_one] at h
    have hpow : ∀ x : ℝ, ∫ t in a..x, (x - t) ^ m / (m.factorial : ℝ) =
        1 / ((m + 1).factorial : ℝ) * (x - a) ^ (m + 1) := by
      intro x
      have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ m) x, integral_pow, sub_self,
        zero_pow (by omega), Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hval : rule.valueOn (fun x ↦ ∫ t in a..x, (x - t) ^ m / (m.factorial : ℝ)) a b =
        ∫ t in a..b, rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b := h
    rw [← hval, show (fun x ↦ ∫ t in a..x, (x - t) ^ m / (m.factorial : ℝ)) =
      fun x ↦ 1 / ((m + 1).factorial : ℝ) * (x - a) ^ (m + 1) from funext hpow,
      valueOn_const_mul, valueOn_sub_pow]
    ring
  have hsplit : ∫ t in a..b, rule.peanoKernel m a b t =
      (∫ t in a..b, (b - t) ^ (m + 1) / ((m + 1).factorial : ℝ)) -
        ∫ t in a..b, rule.valueOn (fun x ↦ (max (x - t) 0) ^ m / m.factorial) a b :=
    intervalIntegral.integral_sub
      ((((continuous_const.sub continuous_id).pow (m + 1)).div_const _).intervalIntegrable a b)
      ((continuous_weightedSum_truncated m a b rule.terms).intervalIntegrable a b)
  rw [hsplit, hfirst, hsecond]
  field_simp

/-- **The error bound of a rule with a one-signed Peano kernel.** Let the rule be exact to
degree `m ≥ 1`, and let its kernel on `[0,1]` be nonpositive everywhere or nonnegative
everywhere. Then on every interval `a < b` and for every `f` of class `Cᵐ⁺¹` with
`‖f⁽ᵐ⁺¹⁾‖ ≤ M` on `[a,b]`, the error is at most
`M (b-a)ᵐ⁺² |moment (m+1) - 1/(m+2)|/(m+1)!`. The constant is the absolute value of the integral
of the kernel, and the bound is attained by `xᵐ⁺¹`. -/
theorem norm_integral_sub_valueOn_le_of_peanoKernel {rule : QuadratureRule} {m : ℕ}
    (hm : m ≠ 0) (hexact : rule.ExactUpTo m)
    (hsign : (∀ u ∈ Icc (0 : ℝ) 1, rule.peanoKernel m 0 1 u ≤ 0) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ rule.peanoKernel m 0 1 u)
    {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖iteratedDerivWithin (m + 1) f (Icc a b) x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - rule.valueOn f a b‖ ≤
      M * (b - a) ^ (m + 2) * |rule.moment (m + 1) - 1 / (m + 2 : ℝ)| /
        (m + 1).factorial := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hunit : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
  have hpow : 0 ≤ (b - a) ^ (m + 1) := pow_nonneg (sub_nonneg.mpr hab.le) _
  -- Either sign of the kernel gives `x (b-a)ᵐ⁺²/(m+1)! M` with `x ≤ |moment - 1/(m+2)|`.
  have hfinal : ∀ x : ℝ, x ≤ |rule.moment (m + 1) - 1 / (m + 2 : ℝ)| →
      (b - a) ^ (m + 2) * x / (m + 1).factorial * M ≤
        M * (b - a) ^ (m + 2) * |rule.moment (m + 1) - 1 / (m + 2 : ℝ)| /
          (m + 1).factorial := by
    intro x hx
    have h0 : 0 ≤ M * (b - a) ^ (m + 2) / ((m + 1).factorial : ℝ) :=
      div_nonneg (mul_nonneg hM0 (pow_nonneg (sub_nonneg.mpr hab.le) _)) (by positivity)
    calc (b - a) ^ (m + 2) * x / (m + 1).factorial * M
        = M * (b - a) ^ (m + 2) / ((m + 1).factorial : ℝ) * x := by ring
      _ ≤ M * (b - a) ^ (m + 2) / ((m + 1).factorial : ℝ) *
          |rule.moment (m + 1) - 1 / (m + 2 : ℝ)| := mul_le_mul_of_nonneg_left hx h0
      _ = _ := by ring
  rw [integral_sub_valueOn_eq_integral_peanoKernel hm hexact hab hf]
  rcases hsign with h | h
  · refine (norm_integral_mul_le_of_nonpos hab.le (rule.continuous_peanoKernel m a b)
      (fun t ht ↦ ?_) hM).trans ?_
    · rw [rule.peanoKernel_eq_unit m hab]
      exact mul_nonpos_of_nonneg_of_nonpos hpow (h _ (hunit t ht))
    · rw [rule.integral_peanoKernel hm hab.le]
      refine (le_of_eq ?_).trans (hfinal _ (le_abs_self _))
      ring
  · refine (norm_integral_mul_le_of_nonneg hab.le (rule.continuous_peanoKernel m a b)
      (fun t ht ↦ ?_) hM).trans ?_
    · rw [rule.peanoKernel_eq_unit m hab]
      exact mul_nonneg hpow (h _ (hunit t ht))
    · rw [rule.integral_peanoKernel hm hab.le]
      refine (le_of_eq ?_).trans (hfinal _ (neg_le_abs _))
      ring

/-- **The mean value form of Peano's remainder.** Let the rule be exact to degree `m ≥ 1`, and
let its kernel on `[0,1]` be negative on all of `(0,1)` or positive on all of `(0,1)`. Then on
every interval `a < b` and for every `f` of class `Cᵐ⁺¹` on `[a,b]` there is a point `ξ` in the
open interval `(a,b)` with
`∫ₐᵇ f - Q(f) = (b-a)ᵐ⁺² (1/(m+2) - moment (m+1))/(m+1)! · f⁽ᵐ⁺¹⁾(ξ)`. This is the form in which
the classical rules print their remainders. -/
theorem exists_integral_sub_valueOn_eq {rule : QuadratureRule} {m : ℕ} (hm : m ≠ 0)
    (hexact : rule.ExactUpTo m)
    (hsign : (∀ u ∈ Ioo (0 : ℝ) 1, rule.peanoKernel m 0 1 u < 0) ∨
      ∀ u ∈ Ioo (0 : ℝ) 1, 0 < rule.peanoKernel m 0 1 u)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x) - rule.valueOn f a b =
      (b - a) ^ (m + 2) * (1 / (m + 2 : ℝ) - rule.moment (m + 1)) / (m + 1).factorial *
        iteratedDerivWithin (m + 1) f (Icc a b) ξ := by
  have hunit : ∀ t ∈ Ioo a b, (t - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨div_pos (sub_pos.mpr ht.1) (sub_pos.mpr hab),
      (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
  have hpow : 0 < (b - a) ^ (m + 1) := pow_pos (sub_pos.mpr hab) _
  have hsign' : (∀ t ∈ Ioo a b, rule.peanoKernel m a b t < 0) ∨
      ∀ t ∈ Ioo a b, 0 < rule.peanoKernel m a b t := by
    rcases hsign with h | h
    · exact Or.inl fun t ht ↦ by
        rw [rule.peanoKernel_eq_unit m hab]
        exact mul_neg_of_pos_of_neg hpow (h _ (hunit t ht))
    · exact Or.inr fun t ht ↦ by
        rw [rule.peanoKernel_eq_unit m hab]
        exact mul_pos hpow (h _ (hunit t ht))
  obtain ⟨ξ, hξ, h⟩ := exists_mem_Ioo_integral_mul_eq hab
    (rule.continuous_peanoKernel m a b).continuousOn
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)) hsign'
  exact ⟨ξ, hξ, by
    rw [integral_sub_valueOn_eq_integral_peanoKernel hm hexact hab hf, h,
      rule.integral_peanoKernel hm hab.le]⟩

end QuadratureRule

/-- **A rule with a one-signed Peano kernel is a panel rule.** Let the rule be exact to degree
`m ≥ 1` and not to degree `m + 1`, with a kernel on `[0,1]` that is nonpositive everywhere or
nonnegative everywhere. Then it is a `PanelRule` of order `m + 1` with the denominator
`(m+1)!/|moment (m+1) - 1/(m+2)|`, the sharp one. -/
noncomputable def PanelRule.ofPeanoKernel (rule : QuadratureRule) (m : ℕ) (hm : m ≠ 0)
    (hexact : rule.ExactUpTo m)
    (hsign : (∀ u ∈ Icc (0 : ℝ) 1, rule.peanoKernel m 0 1 u ≤ 0) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ rule.peanoKernel m 0 1 u)
    (hmoment : rule.moment (m + 1) ≠ 1 / (m + 2 : ℝ)) : PanelRule (m + 1) where
  rule := rule
  denominator := (m + 1).factorial / |rule.moment (m + 1) - 1 / (m + 2 : ℝ)|
  denominator_pos := div_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hmoment))
  norm_integral_sub_valueOn_le := fun hab hf hM ↦ by
    refine (QuadratureRule.norm_integral_sub_valueOn_le_of_peanoKernel hm hexact hsign hab hf
      hM).trans_eq ?_
    rw [div_div_eq_mul_div]

end CAS.Continuum
