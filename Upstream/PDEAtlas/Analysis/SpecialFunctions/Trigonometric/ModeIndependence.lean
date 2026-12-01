/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Trigonometric modes of distinct frequencies are independent on every interval

## Motivation

A finite sum `∑ₖ cₖ sin (ωₖ β + δ)` with distinct positive frequencies vanishes on an open
interval. Are all its coefficients zero?

## The idea

Let `ω_N` be the largest frequency and `s > 0` a small step. The combination
`f (β + s) + f (β - s) - 2 cos (ω_N s) f (β)` of translates of the sum `f` multiplies the mode
of frequency `ω` by `2 cos (ω s) - 2 cos (ω_N s)`. So it removes the top mode, and for
`ω_N s ≤ π` it multiplies every lower mode by a positive number, since the cosine decreases on
`[0, π]`. The combination vanishes on a smaller interval, and an induction on the number of
modes gives the lower coefficients. The top mode alone then vanishes on the interval. It cannot
vanish at two points closer than half a period, so its coefficient is zero. No derivative and no
integral is used.

## Main results

Both for all strictly increasing sequences of positive frequencies, every phase `δ`, every
number of modes and every nonempty open interval.

* `eq_zero_of_sum_mul_sin_add_eq_zero`: if `∑_{k < N} c k · sin (ω k · β + δ) = 0` for every `β`
  of the interval, then `c k = 0` for every `k < N`.
* `eq_of_sum_mul_sin_add_eq`: two such sums that agree on the interval have the same
  coefficients.

## Relations

The phase `δ = 0` gives sines and `δ = π / 2` gives cosines (`Real.sin_add_pi_div_two`). The
radial bases `sin ((2m - 1) β)`, `cos ((2m - 1) β)` and `sin (2mβ)` of Hou, Wang and Yang
(arXiv:2509.25116v3, (5.17) and p. 55) are of this form; BlowupZoo uses the theorem to show that
the relations (5.18) and (5.19) are the only way to make a truncated field divergence free.

## What stays open

Sums that mix sines and cosines of the same frequency, and sums with a zero frequency, are not
covered.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

/-- **Independence of trigonometric modes on an interval.** Let `ω` be a strictly increasing
sequence of positive frequencies and `δ` a phase. If `∑_{k < N} c k · sin (ω k · β + δ) = 0` for
every `β` in a nonempty open interval `(a, b)`, then `c k = 0` for every `k < N`.

The proof is an induction on `N`. With a step `s > 0`, `ω N · s ≤ π` and `s ≤ (b - a) / 4`, the
sum `f (β + s) + f (β - s) - 2 cos (ω N s) f (β)` has the coefficients
`c k (2 cos (ω k s) - 2 cos (ω N s))` for `k < N` and no top mode, and it vanishes on
`(a + s, b - s)`. The factors are positive, so the induction hypothesis gives `c k = 0` for
`k < N`. Then `c N sin (ω N β + δ) = 0` on `(a, b)`, and the sine cannot vanish at two points
whose distance `d` has `0 < ω N d < π`. -/
theorem eq_zero_of_sum_mul_sin_add_eq_zero {ω : ℕ → ℝ} (hω : StrictMono ω) (hω0 : 0 < ω 0)
    (δ : ℝ) (N : ℕ) {a b : ℝ} (hab : a < b) {c : ℕ → ℝ}
    (h : ∀ β ∈ Set.Ioo a b, ∑ k ∈ range N, c k * Real.sin (ω k * β + δ) = 0) :
    ∀ k < N, c k = 0 := by
  induction N generalizing a b c with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    have hωpos (k : ℕ) : 0 < ω k := lt_of_lt_of_le hω0 (hω.monotone (Nat.zero_le k))
    -- a step `s` with `ω N s ≤ π` that leaves room in the interval
    obtain ⟨s, hs0, hsπ, hsab⟩ : ∃ s : ℝ, 0 < s ∧ ω N * s ≤ Real.pi ∧ s ≤ (b - a) / 4 := by
      refine ⟨min (Real.pi / ω N) ((b - a) / 4),
        lt_min (div_pos Real.pi_pos (hωpos N)) (by linarith), ?_, min_le_right _ _⟩
      calc ω N * min (Real.pi / ω N) ((b - a) / 4) ≤ ω N * (Real.pi / ω N) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (hωpos N).le
        _ = Real.pi := mul_div_cancel₀ _ (hωpos N).ne'
    -- the factors of the lower modes are positive: the cosine decreases on `[0, π]`
    have hmult (k : ℕ) (hk : k < N) :
        0 < 2 * Real.cos (ω k * s) - 2 * Real.cos (ω N * s) := by
      have hlt : ω k * s < ω N * s := mul_lt_mul_of_pos_right (hω hk) hs0
      have hcos := Real.strictAntiOn_cos ⟨(mul_pos (hωpos k) hs0).le, hlt.le.trans hsπ⟩
        ⟨(mul_pos (hωpos N) hs0).le, hsπ⟩ hlt
      linarith
    -- the combination of translates vanishes on the smaller interval
    have hlow : ∀ β ∈ Set.Ioo (a + s) (b - s), ∑ k ∈ range N,
        (c k * (2 * Real.cos (ω k * s) - 2 * Real.cos (ω N * s))) *
          Real.sin (ω k * β + δ) = 0 := by
      intro β hβ
      have h1 := h (β + s) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have h2 := h (β - s) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have h3 := h β ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      -- each mode: `sin (x + y) + sin (x - y) = 2 sin x cos y`
      have hterm (k : ℕ) : (c k * (2 * Real.cos (ω k * s) - 2 * Real.cos (ω N * s))) *
          Real.sin (ω k * β + δ) =
          c k * Real.sin (ω k * (β + s) + δ) + c k * Real.sin (ω k * (β - s) + δ) -
            2 * Real.cos (ω N * s) * (c k * Real.sin (ω k * β + δ)) := by
        rw [show ω k * (β + s) + δ = ω k * β + δ + ω k * s by ring,
          show ω k * (β - s) + δ = ω k * β + δ - ω k * s by ring,
          Real.sin_add (ω k * β + δ) (ω k * s), Real.sin_sub (ω k * β + δ) (ω k * s)]
        ring
      have hsum : ∑ k ∈ range (N + 1), (c k * (2 * Real.cos (ω k * s) -
          2 * Real.cos (ω N * s))) * Real.sin (ω k * β + δ) =
          ∑ k ∈ range (N + 1), c k * Real.sin (ω k * (β + s) + δ) +
            ∑ k ∈ range (N + 1), c k * Real.sin (ω k * (β - s) + δ) -
            2 * Real.cos (ω N * s) * ∑ k ∈ range (N + 1), c k * Real.sin (ω k * β + δ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      rw [h1, h2, h3, Finset.sum_range_succ] at hsum
      -- the term of index `N` has the factor `2 cos (ω N s) - 2 cos (ω N s)`
      linear_combination hsum
    have hc' := ih (a := a + s) (b := b - s) (by linarith)
      (c := fun k ↦ c k * (2 * Real.cos (ω k * s) - 2 * Real.cos (ω N * s))) hlow
    have hlowzero : ∀ k < N, c k = 0 := fun k hk ↦
      (mul_eq_zero.mp (hc' k hk)).resolve_right (hmult k hk).ne'
    -- the top mode alone vanishes on the interval
    have htop : ∀ β ∈ Set.Ioo a b, c N * Real.sin (ω N * β + δ) = 0 := by
      intro β hβ
      have h1 := h β hβ
      have hz : ∑ k ∈ range N, c k * Real.sin (ω k * β + δ) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hlowzero k (Finset.mem_range.mp hk), zero_mul]
      rw [Finset.sum_range_succ, hz, zero_add] at h1
      exact h1
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hkN
    · exact hlowzero k hk'
    · rw [hkN]
      by_contra hne
      -- two points of the interval at distance `d` with `0 < ω N d < π`
      obtain ⟨d, hd0, hdπ, hdab⟩ : ∃ d : ℝ, 0 < d ∧ ω N * d < Real.pi ∧ d ≤ (b - a) / 4 := by
        have h2pos : 0 < 2 * ω N := mul_pos two_pos (hωpos N)
        have hd0 : 0 < min (Real.pi / (2 * ω N)) ((b - a) / 4) :=
          lt_min (div_pos Real.pi_pos h2pos) (by linarith)
        refine ⟨min (Real.pi / (2 * ω N)) ((b - a) / 4), hd0, ?_, min_le_right _ _⟩
        have hle := (le_div_iff₀ h2pos).mp (min_le_left (Real.pi / (2 * ω N)) ((b - a) / 4))
        have hpos := mul_pos (hωpos N) hd0
        linarith [Real.pi_pos]
      have h0 := (mul_eq_zero.mp (htop ((a + b) / 2) ⟨by linarith, by linarith⟩)).resolve_left hne
      have h1 := (mul_eq_zero.mp
        (htop ((a + b) / 2 + d) ⟨by linarith, by linarith⟩)).resolve_left hne
      have hsub := Real.sin_sub (ω N * ((a + b) / 2 + d) + δ) (ω N * ((a + b) / 2) + δ)
      rw [h1, h0, zero_mul, mul_zero, sub_zero] at hsub
      have hpos : 0 < Real.sin (ω N * ((a + b) / 2 + d) + δ - (ω N * ((a + b) / 2) + δ)) := by
        rw [show ω N * ((a + b) / 2 + d) + δ - (ω N * ((a + b) / 2) + δ) = ω N * d by ring]
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (hωpos N) hd0) hdπ
      exact hpos.ne' hsub

/-- **Uniqueness of the coefficients of a trigonometric sum on an interval.** Let `ω` be a
strictly increasing sequence of positive frequencies and `δ` a phase. If
`∑_{k < N} c k · sin (ω k · β + δ) = ∑_{k < N} d k · sin (ω k · β + δ)` for every `β` in a nonempty
open interval, then `c k = d k` for every `k < N`. This is
`eq_zero_of_sum_mul_sin_add_eq_zero` for the differences `c k - d k`. -/
theorem eq_of_sum_mul_sin_add_eq {ω : ℕ → ℝ} (hω : StrictMono ω) (hω0 : 0 < ω 0) (δ : ℝ)
    (N : ℕ) {a b : ℝ} (hab : a < b) {c d : ℕ → ℝ}
    (h : ∀ β ∈ Set.Ioo a b, ∑ k ∈ range N, c k * Real.sin (ω k * β + δ) =
      ∑ k ∈ range N, d k * Real.sin (ω k * β + δ)) :
    ∀ k < N, c k = d k := by
  have hzero : ∀ β ∈ Set.Ioo a b,
      ∑ k ∈ range N, (c k - d k) * Real.sin (ω k * β + δ) = 0 := by
    intro β hβ
    have hsplit : ∑ k ∈ range N, (c k - d k) * Real.sin (ω k * β + δ) =
        ∑ k ∈ range N, c k * Real.sin (ω k * β + δ) -
          ∑ k ∈ range N, d k * Real.sin (ω k * β + δ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sub_mul _ _ _
    rw [hsplit, h β hβ, sub_self]
  exact fun k hk ↦ sub_eq_zero.mp
    (eq_zero_of_sum_mul_sin_add_eq_zero hω hω0 δ N hab (c := fun k ↦ c k - d k) hzero k hk)

end PDE.Analysis
