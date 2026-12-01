/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.RemainderBounds

/-!
# Derivative bounds of a finite sum of products, up to a given order

## Motivation

The radial rule for a Gram matrix on the ball needs bounds of the derivatives of orders `1` and
`64` of a radial function that is a finite sum of products of two radial factors and a constant
(arXiv:2509.25116v3, Section 4.5.1, p. 43, for the matrices of Hou, Wang and Yang). A factor
that comes from a table in the compactified radius has derivative bounds that grow like a
factorial, so they are of exponential type only up to a given order. Which bound does the sum
have at the order `n`, if the factors have bounds `a ρ ^ e` for the orders `e ≤ n` only?

## The idea

Leibniz's rule bounds the `n`-th derivative of a product by the binomial convolution of the
bounds of the two factors, and the convolution uses the orders `e ≤ n` only. If these bounds
are at most `a ρ ^ e` and `b σ ^ e`, the convolution is at most `a b (ρ + σ) ^ n` by the
binomial theorem. The sum over the terms is the triangle inequality.

## Main results

* `sum_choose_mul_mul_le_pow` (all sequences `A`, `B`, all `n`): the convolution of two
  sequences that are at most `a ρ ^ e` and `b σ ^ e` for `e ≤ n` is at most `a b (ρ + σ) ^ n`.
* `abs_iteratedDeriv_sum_sum_sum_mul_mul_le` (all finite families of smooth factors with
  derivative bounds on a set, all `n`, all points of the set): the `n`-th derivative of
  `∑_k ∑_i ∑_j u_{k i} v_{k j} I_{k i j}` is at most
  `∑_k ∑_i ∑_j |I_{k i j}| c_{k i} d_{k j} (ρ_{k i} + σ_{k j}) ^ n`.
* `prod_arctanRate_le_pow` (all `D`, all `n ≤ N + 1`): the products `∏_{t < n} (D + 2t) / c` of
  the derivative bounds of a trigonometric sum in `arctan (r / c)` are at most
  `((D + 2N) / c) ^ n`.

## Relations

`PDE.Analysis.IteratedDerivBoundOn.mul` is Leibniz's rule for bounds, and
`IteratedDerivBoundOn.mul_pow` the case of bounds of exponential type at all orders, where the
convolution equals `a b (ρ + σ) ^ n`. Level 8's `IteratedDerivBoundOn.finsetSum` adds bounds
along finite sums. Level 8's `FiniteRank.radialConv_le` is the convolution of a bound of
exponential type up to `n` with a sum of exponentials, and its `FiniteRank.prod_ppRate_le` is
`prod_arctanRate_le_pow` for `D = 1202`, `c = 22`, `N = 63` (linked in
`InverseResidual/BallRadialTerms.lean`). The products are those of
`PDE.Analysis.iteratedDerivBoundOn_trigTermsEval_arctan`. The first and the third statement
are about real numbers only and are candidates for PDEAtlas, next to `IteratedDerivBoundOn`.

## What stays open

Nothing in these statements. A version for products of more than two factors is not written.
-/

@[expose] public noncomputable section

open Finset PDE.Analysis
open NavierStokes.Nonuniqueness.Ball (IteratedDerivBoundOn.finsetSum)
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **Leibniz's convolution of two bounds of exponential type up to the order `n`.** If the
nonnegative numbers `A e`, `B e` are at most `a ρ ^ e` and `b σ ^ e` for all `e ≤ n`, then
`∑_{i ≤ n} C(n, i) A i B (n - i) ≤ a b (ρ + σ) ^ n`. For bounds of exponential type at all
orders this is the equality inside `IteratedDerivBoundOn.mul_pow`. -/
theorem sum_choose_mul_mul_le_pow {n : ℕ} {A B : ℕ → ℝ} {a b ρ σ : ℝ}
    (hA0 : ∀ e : ℕ, e ≤ n → 0 ≤ A e) (hB0 : ∀ e : ℕ, e ≤ n → 0 ≤ B e)
    (hA : ∀ e : ℕ, e ≤ n → A e ≤ a * ρ ^ e) (hB : ∀ e : ℕ, e ≤ n → B e ≤ b * σ ^ e) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A i * B (n - i) ≤ a * b * (ρ + σ) ^ n := by
  have hterm : ∀ i ∈ range (n + 1), (n.choose i : ℝ) * A i * B (n - i) ≤
      (n.choose i : ℝ) * (a * ρ ^ i) * (b * σ ^ (n - i)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h := mul_le_mul (hA i hi') (hB (n - i) (Nat.sub_le n i)) (hB0 (n - i) (Nat.sub_le n i))
      ((hA0 i hi').trans (hA i hi'))
    have hc : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    calc (n.choose i : ℝ) * A i * B (n - i) = (n.choose i : ℝ) * (A i * B (n - i)) := by ring
      _ ≤ (n.choose i : ℝ) * (a * ρ ^ i * (b * σ ^ (n - i))) := mul_le_mul_of_nonneg_left h hc
      _ = (n.choose i : ℝ) * (a * ρ ^ i) * (b * σ ^ (n - i)) := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The derivative of order `n` of a finite sum of products of two factors and a constant.**
Let `u k i` and `v k j` be smooth with derivative bounds `A k i` and `B k j` on a set `s`, and
let these bounds be at most `c k i · ρ k i ^ e` and `d k j · σ k j ^ e` for the orders `e ≤ n`.
Then at every point of `s` the `n`-th derivative of `∑_k ∑_i ∑_j u_{k i} v_{k j} I_{k i j}` is
at most `∑_k ∑_i ∑_j |I_{k i j}| c_{k i} d_{k j} (ρ_{k i} + σ_{k j}) ^ n` in absolute value.
Nothing is asked of the bounds beyond the order `n`. -/
theorem abs_iteratedDeriv_sum_sum_sum_mul_mul_le {K S T : Type*} [Fintype K] [Fintype S]
    [Fintype T] {u : K → S → ℝ → ℝ} {v : K → T → ℝ → ℝ} (I : K → S → T → ℝ) {s : Set ℝ}
    {A : K → S → ℕ → ℝ} {B : K → T → ℕ → ℝ} (hu : ∀ k i, ContDiff ℝ ∞ (u k i))
    (hv : ∀ k j, ContDiff ℝ ∞ (v k j)) (hA : ∀ k i, IteratedDerivBoundOn (u k i) s (A k i))
    (hB : ∀ k j, IteratedDerivBoundOn (v k j) s (B k j)) {n : ℕ} {c ρ : K → S → ℝ}
    {d σ : K → T → ℝ} (hAn : ∀ k i, ∀ e : ℕ, e ≤ n → A k i e ≤ c k i * ρ k i ^ e)
    (hBn : ∀ k j, ∀ e : ℕ, e ≤ n → B k j e ≤ d k j * σ k j ^ e) {x : ℝ} (hx : x ∈ s) :
    |iteratedDeriv n (fun r ↦ ∑ k, ∑ i, ∑ j, u k i r * v k j r * I k i j) x| ≤
      ∑ k, ∑ i, ∑ j, |I k i j| * (c k i * d k j * (ρ k i + σ k j) ^ n) := by
  have hc (k : K) (i : S) (j : T) : ContDiff ℝ ∞ fun r ↦ u k i r * v k j r * I k i j :=
    ((hu k i).mul (hv k j)).mul contDiff_const
  have hterm (k : K) (i : S) (j : T) :
      IteratedDerivBoundOn (fun r ↦ u k i r * v k j r * I k i j) s fun m ↦
        |I k i j| * ∑ e ∈ range (m + 1), (m.choose e : ℝ) * A k i e * B k j (m - e) :=
    (((hA k i).mul (hu k i) (hv k j) (hB k j)).const_mul (I k i j)).congr
      (funext fun r ↦ mul_comm _ _)
  have hsum : IteratedDerivBoundOn (fun r ↦ ∑ k, ∑ i, ∑ j, u k i r * v k j r * I k i j) s
      fun m ↦ ∑ k, ∑ i, ∑ j,
        |I k i j| * ∑ e ∈ range (m + 1), (m.choose e : ℝ) * A k i e * B k j (m - e) :=
    IteratedDerivBoundOn.finsetSum (t := Finset.univ)
      (f := fun k r ↦ ∑ i, ∑ j, u k i r * v k j r * I k i j)
      (fun k _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hc k i j)
      fun k _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
        (f := fun i r ↦ ∑ j, u k i r * v k j r * I k i j)
        (fun i _ ↦ ContDiff.sum fun j _ ↦ hc k i j)
        fun i _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
          (f := fun j r ↦ u k i r * v k j r * I k i j) (fun j _ ↦ hc k i j)
          fun j _ ↦ hterm k i j
  refine (hsum n x hx).trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact sum_choose_mul_mul_le_pow (A := A k i) (B := B k j)
    (fun e _ ↦ (abs_nonneg _).trans (hA k i e x hx))
    (fun e _ ↦ (abs_nonneg _).trans (hB k j e x hx)) (hAn k i) (hBn k j)

/-- **The products of the derivative bounds of a trigonometric sum in `arctan (r / c)` are of
exponential type up to an order.** For `c > 0` and `n ≤ N + 1`,
`∏_{t < n} (D + 2t) / c ≤ ((D + 2N) / c) ^ n`. -/
theorem prod_arctanRate_le_pow (D : ℕ) {c : ℝ} (hc : 0 < c) {n N : ℕ} (hn : n ≤ N + 1) :
    ∏ t ∈ range n, ((D + 2 * t : ℕ) : ℝ) / c ≤ (((D + 2 * N : ℕ) : ℝ) / c) ^ n := by
  calc ∏ t ∈ range n, ((D + 2 * t : ℕ) : ℝ) / c
      ≤ ∏ _t ∈ range n, ((D + 2 * N : ℕ) : ℝ) / c :=
        Finset.prod_le_prod₀ (fun t _ ↦ div_nonneg (Nat.cast_nonneg _) hc.le) fun t ht ↦
          div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (by have := Finset.mem_range.mp ht; omega)) hc.le
    _ = (((D + 2 * N : ℕ) : ℝ) / c) ^ n := by rw [Finset.prod_const, Finset.card_range]

end NavierStokes.Nonuniqueness.Exact.Forcing
