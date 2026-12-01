/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Legendre.CosineExpansion
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The cosine coefficients of the Legendre polynomials add up to one

## Motivation

`CosineSeries` gives the coefficients `c_j` with `P_n (cos θ) · ∑ⱼ c_j = ∑ⱼ c_j cos (k_j θ)`. Is
the sum `∑ⱼ c_j` equal to `1` for every degree, so that the cosine series is `P_n (cos θ)` itself?

## The idea

Write `a k = (2k choose k) / 4 ^ k` (`halfCentralBinomial`). The coefficients of `P_n (cos θ)` are
the products `a k · a (n - k)`, taken once for each `k ≤ n`, so their sum is the convolution
`C n = ∑_{i + j = n} a i · a j`. The numbers `a k` satisfy `(k + 1) a (k + 1) = (k + 1/2) a k`.
Multiply `C (n + 1)` by `n + 1 = i + j`, use the symmetry of the sum in `i` and `j` and shift the
index: the result is `(n + 1) C n`. So `C (n + 1) = C n`, and `C 0 = 1`.

## Main results

All for every degree.

* `sum_antidiagonal_halfCentralBinomial`: `∑_{i + j = n} a i · a j = 1`.
* `sum_range_evenCosineCoefficient`, `sum_range_oddCosineCoefficient`: the cosine coefficients of
  `P_{2N}` and of `P_{2N+1}` add up to `1`.
* `zonalHarmonic_even_eq_cosineSeries`, `zonalHarmonic_odd_eq_cosineSeries`:
  `S_{2N} (θ) = ∑ⱼ c_j cos (2jθ)` and `S_{2N+1} (θ) = ∑ⱼ c_j cos ((2j + 1) θ)`.

## Relations

Uses `PDE.Analysis.halfCentralBinomial_succ`, `PDE.Analysis.evenCosineCoefficient`,
`PDE.Analysis.oddCosineCoefficient` (`CosineSeries`) and `zonalHarmonic_even_eq`,
`zonalHarmonic_odd_eq` (`CosineExpansion`), which have the sum of the coefficients as a
denominator. `NavierStokes.Nonuniqueness.Ball.sum_evenCosineCoefficient_eq_one` and
`sum_oddCosineCoefficient_eq_one` of BlowupZoo check the two sums for `N < 50` in the kernel; the
theorems here are the same statements for every `N`, and `zonalHarmonic_even_eq_series`,
`zonalHarmonic_odd_eq_series` there become the two series here.

## What stays open

Nothing in this module. The identity `∑ₖ (2k choose k) (2(n-k) choose n-k) = 4ⁿ` for the central
binomial coefficients of Mathlib follows with `halfCentralBinomial_eq` and is not stated here.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

/-- The recurrence of the normalized double factorials without a division:
`(k + 1) a (k + 1) = (k + 1/2) a k`. -/
theorem succ_mul_halfCentralBinomial_succ (k : ℕ) :
    ((k : ℚ) + 1) * halfCentralBinomial (k + 1) = ((k : ℚ) + 1 / 2) * halfCentralBinomial k := by
  have hk : (2 * ((k : ℚ) + 1)) ≠ 0 := by positivity
  have h := mul_one_div_cancel hk
  rw [halfCentralBinomial_succ]
  linear_combination (-(1 / 2 : ℚ) * halfCentralBinomial k) * h

/-- **The convolution of the normalized double factorials.** For every `n`,
`∑_{i + j = n} a i · a j = 1` with `a k = (2k choose k) / 4 ^ k`. The proof multiplies the sum
of degree `n + 1` by `n + 1 = i + j`, uses the symmetry in `i` and `j`, shifts the index and
applies `(i + 1) a (i + 1) = (i + 1/2) a i`. This gives `(n + 1)` times the sum of degree
`n`. -/
theorem sum_antidiagonal_halfCentralBinomial (n : ℕ) :
    ∑ p ∈ antidiagonal n, halfCentralBinomial p.1 * halfCentralBinomial p.2 = 1 := by
  -- the first moment in `i` is the first moment in `j`
  have hsym (m : ℕ) :
      ∑ p ∈ antidiagonal m, (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) =
        ∑ p ∈ antidiagonal m, (p.2 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) :=
    calc ∑ p ∈ antidiagonal m, (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2)
        = ∑ p ∈ antidiagonal m, (p.swap.2 : ℚ) *
            (halfCentralBinomial p.swap.1 * halfCentralBinomial p.swap.2) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp only [Prod.fst_swap, Prod.snd_swap]
            ring
      _ = ∑ p ∈ antidiagonal m, (p.2 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) :=
          Finset.Nat.sum_antidiagonal_swap
            (f := fun p : ℕ × ℕ ↦ (p.2 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2))
  -- `m` times the sum is twice the first moment
  have hmom (m : ℕ) :
      (m : ℚ) * ∑ p ∈ antidiagonal m, halfCentralBinomial p.1 * halfCentralBinomial p.2 =
        2 * ∑ p ∈ antidiagonal m,
          (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) := by
    have h1 : (m : ℚ) * ∑ p ∈ antidiagonal m, halfCentralBinomial p.1 * halfCentralBinomial p.2 =
        ∑ p ∈ antidiagonal m, (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) +
          ∑ p ∈ antidiagonal m,
            (p.2 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : (p.1 : ℚ) + p.2 = m := by exact_mod_cast mem_antidiagonal.mp hp
      linear_combination (-(halfCentralBinomial p.1 * halfCentralBinomial p.2)) * hpm
    rw [h1, ← hsym m]
    ring
  induction n with
  | zero => simp [halfCentralBinomial]
  | succ n ih =>
    -- the first moment of degree `n + 1` after the shift of the index
    have hshift : ∑ p ∈ antidiagonal (n + 1),
        (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) =
        ∑ p ∈ antidiagonal n, (p.1 : ℚ) * (halfCentralBinomial p.1 * halfCentralBinomial p.2) +
          1 / 2 * ∑ p ∈ antidiagonal n, halfCentralBinomial p.1 * halfCentralBinomial p.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hk := succ_mul_halfCentralBinomial_succ p.1
      push_cast
      linear_combination (halfCentralBinomial p.2) * hk
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h1 := hmom (n + 1)
    have h2 := hmom n
    rw [hshift] at h1
    push_cast at h1
    have h3 : ((n : ℚ) + 1) *
        ∑ p ∈ antidiagonal (n + 1), halfCentralBinomial p.1 * halfCentralBinomial p.2 =
        ((n : ℚ) + 1) * 1 := by
      linear_combination h1 - h2 + ((n : ℚ) + 1) * ih
    exact mul_left_cancel₀ hne h3

/-- **The cosine coefficients of `P_{2N}` add up to one**, for every `N`. The coefficients are
`a N ²` and `2 a (N + j) a (N - j)` for `1 ≤ j ≤ N`, which is the convolution
`∑_{k ≤ 2N} a k · a (2N - k)` with the terms `k = N - j` and `k = N + j` taken together. -/
theorem sum_range_evenCosineCoefficient (N : ℕ) :
    ∑ j ∈ range (N + 1), evenCosineCoefficient N j = 1 := by
  have hC : ∑ k ∈ range (N + (N + 1)),
      halfCentralBinomial k * halfCentralBinomial (2 * N - k) = 1 := by
    have h := sum_antidiagonal_halfCentralBinomial (2 * N)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ halfCentralBinomial i * halfCentralBinomial j) (2 * N)] at h
    rw [show N + (N + 1) = (2 * N).succ by omega]
    exact h
  -- the terms `k < N`, read downwards from `N - 1`
  have hlow : ∑ k ∈ range N, halfCentralBinomial k * halfCentralBinomial (2 * N - k) =
      ∑ j ∈ range N, halfCentralBinomial (N + (j + 1)) * halfCentralBinomial (N - (j + 1)) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ halfCentralBinomial k * halfCentralBinomial (2 * N - k)) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [show N - 1 - j = N - (j + 1) by omega, show 2 * N - (N - (j + 1)) = N + (j + 1) by omega]
    exact mul_comm _ _
  -- the terms `k ≥ N`
  have hup : ∑ x ∈ range (N + 1),
      halfCentralBinomial (N + x) * halfCentralBinomial (2 * N - (N + x)) =
      ∑ j ∈ range N, halfCentralBinomial (N + (j + 1)) * halfCentralBinomial (N - (j + 1)) +
        halfCentralBinomial N * halfCentralBinomial N := by
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * N - (N + (j + 1)) = N - (j + 1) by omega]
    · rw [Nat.add_zero, show 2 * N - N = N by omega]
  -- the cosine coefficients
  have hev : ∑ j ∈ range (N + 1), evenCosineCoefficient N j =
      2 * ∑ j ∈ range N, halfCentralBinomial (N + (j + 1)) * halfCentralBinomial (N - (j + 1)) +
        halfCentralBinomial N * halfCentralBinomial N := by
    rw [Finset.sum_range_succ']
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 1 ≤ N := Finset.mem_range.mp hj
      simp only [evenCosineCoefficient, hj', ↓reduceIte, Nat.add_one_ne_zero]
      ring
    · simp [evenCosineCoefficient]
  rw [Finset.sum_range_add, hlow, hup] at hC
  rw [hev]
  linear_combination hC

/-- **The cosine coefficients of `P_{2N+1}` add up to one**, for every `N`. The coefficients are
`2 a (N + j + 1) a (N - j)` for `j ≤ N`, which is the convolution
`∑_{k ≤ 2N + 1} a k · a (2N + 1 - k)` with the terms `k = N - j` and `k = N + j + 1` taken
together. -/
theorem sum_range_oddCosineCoefficient (N : ℕ) :
    ∑ j ∈ range (N + 1), oddCosineCoefficient N j = 1 := by
  have hC : ∑ k ∈ range (N + 1 + (N + 1)),
      halfCentralBinomial k * halfCentralBinomial (2 * N + 1 - k) = 1 := by
    have h := sum_antidiagonal_halfCentralBinomial (2 * N + 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ halfCentralBinomial i * halfCentralBinomial j) (2 * N + 1)] at h
    rw [show N + 1 + (N + 1) = (2 * N + 1).succ by omega]
    exact h
  -- the terms `k ≤ N`, read downwards from `N`
  have hlow : ∑ k ∈ range (N + 1),
      halfCentralBinomial k * halfCentralBinomial (2 * N + 1 - k) =
      ∑ j ∈ range (N + 1), halfCentralBinomial (N + j + 1) * halfCentralBinomial (N - j) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ halfCentralBinomial k * halfCentralBinomial (2 * N + 1 - k)) (N + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [show N + 1 - 1 - j = N - j by omega, show 2 * N + 1 - (N - j) = N + j + 1 by omega]
    exact mul_comm _ _
  -- the terms `k > N`
  have hup : ∑ x ∈ range (N + 1),
      halfCentralBinomial (N + 1 + x) * halfCentralBinomial (2 * N + 1 - (N + 1 + x)) =
      ∑ j ∈ range (N + 1), halfCentralBinomial (N + j + 1) * halfCentralBinomial (N - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show N + 1 + j = N + j + 1 by omega, show 2 * N + 1 - (N + j + 1) = N - j by omega]
  -- the cosine coefficients
  have hodd : ∑ j ∈ range (N + 1), oddCosineCoefficient N j =
      2 * ∑ j ∈ range (N + 1), halfCentralBinomial (N + j + 1) * halfCentralBinomial (N - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ N := Finset.mem_range_succ_iff.mp hj
    simp only [oddCosineCoefficient, hj', ↓reduceIte]
    ring
  rw [Finset.sum_range_add, hlow, hup] at hC
  rw [hodd]
  linear_combination hC

end PDE.Analysis

namespace PDE.Analysis.SpecialFunctions

/-- **`S_{2N}` is its cosine series**, for every `N`:
`S_{2N} (θ) = ∑_{j ≤ N} c_j cos (2jθ)` with `c_j = PDE.Analysis.evenCosineCoefficient N j`. This is
`zonalHarmonic_even_eq` with the sum of the coefficients evaluated. -/
theorem zonalHarmonic_even_eq_cosineSeries (N : ℕ) (θ : ℝ) :
    zonalHarmonic (2 * N) θ = ∑ j ∈ Finset.range (N + 1),
      (PDE.Analysis.evenCosineCoefficient N j : ℝ) * Real.cos ((2 * j : ℕ) * θ) := by
  have h : ∑ j ∈ Finset.range (N + 1), (PDE.Analysis.evenCosineCoefficient N j : ℝ) = 1 := by
    exact_mod_cast PDE.Analysis.sum_range_evenCosineCoefficient N
  rw [zonalHarmonic_even_eq, h, div_one]

/-- **`S_{2N+1}` is its cosine series**, for every `N`:
`S_{2N+1} (θ) = ∑_{j ≤ N} c_j cos ((2j + 1) θ)` with
`c_j = PDE.Analysis.oddCosineCoefficient N j`. This is `zonalHarmonic_odd_eq` with the sum of the
coefficients evaluated. -/
theorem zonalHarmonic_odd_eq_cosineSeries (N : ℕ) (θ : ℝ) :
    zonalHarmonic (2 * N + 1) θ = ∑ j ∈ Finset.range (N + 1),
      (PDE.Analysis.oddCosineCoefficient N j : ℝ) * Real.cos ((2 * j + 1 : ℕ) * θ) := by
  have h : ∑ j ∈ Finset.range (N + 1), (PDE.Analysis.oddCosineCoefficient N j : ℝ) = 1 := by
    exact_mod_cast PDE.Analysis.sum_range_oddCosineCoefficient N
  rw [zonalHarmonic_odd_eq, h, div_one]

end PDE.Analysis.SpecialFunctions
