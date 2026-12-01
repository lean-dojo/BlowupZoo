/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SinWeightBounds

/-!
# A lower bound of the sine weights from the stored upper bounds

## Motivation

`sinWeightUpper N q word n / (N 2^q)` is an upper bound of the sine weight
`quarterSinWeight N n`. A sum with weights of both signs in another variable needs the sine
weights from below as well. How far above the weight can the stored bound be?

## The idea

The stored bound rounds `N` quotients up and `N` quotients down, multiplies by a factor that is
at most `2`, and adds `2^(q - 61)` for the error of the table. Each rounding loses less than
one unit, so the natural-number difference is at most the exact numerator plus `2N`
(`sinWeightPos_sub_sinWeightNeg_le`). The exact numerator gives the approximate weight
(`quarterSinWeightApprox_eq`), which is within `2^(q - 61)` units of the weight. So the stored
bound exceeds the weight by at most `2^(q - 60) + 4N` units of `1 / (N 2^q)`. If the natural
subtraction in the stored bound is cut at zero, the claim is weaker than the positivity of the
weight.

## Main results

All for every `N > 0`, every `q ≥ 63`, every table of words and every node (scope: all).

* `natCast_ceilDiv_le`, `sub_one_le_natCast_div`: a rounded quotient is within one of the
  quotient.
* `sinWeightPos_sub_sinWeightNeg_le`: the rounded numerator against the exact one.
* `sinWeightUpper_sub_le_quarterSinWeight`: the lower bound.
* `one_sub_mul_le_of_sub_le`: the relative form `(1 - ρ) w / K ≤ ω` from `(w - e) / K ≤ ω`
  and `e ≤ ρ w`.

## Relations

This is the other side of `quarterSinWeight_le_sinWeightUpper`, with the same hypothesis.
`le_natCast_ceilDiv` is the other side of `natCast_ceilDiv_le`. The residual certificate of the
eigenpair uses the relative form with `q = 100`, `N = 1410` and `ρ = 2^-47`, after a check that
the stored weights are at least `2^88`. This module belongs in SymLean, next to
`CAS/Numerics/SinWeightBounds.lean`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open CAS.Analysis Finset

/-- A quotient rounded up, computed as `(a + d - 1) / d` in `ℕ`, is at most `a / d + 1`. -/
theorem natCast_ceilDiv_le (a d : ℕ) (hd : 0 < d) :
    (((a + d - 1) / d : ℕ) : ℝ) ≤ (a : ℝ) / d + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : ((a + d - 1 : ℕ) : ℝ) ≤ (a : ℝ) + d := by
    have h : a + d - 1 ≤ a + d := Nat.sub_le _ _
    exact_mod_cast h
  calc (((a + d - 1) / d : ℕ) : ℝ) ≤ ((a + d - 1 : ℕ) : ℝ) / d := Nat.cast_div_le
    _ ≤ ((a : ℝ) + d) / d := div_le_div_of_nonneg_right h2 hd'.le
    _ = (a : ℝ) / d + 1 := by rw [add_div, div_self hd'.ne']

/-- A quotient rounded down in `ℕ` is at least `a / d - 1`. -/
theorem sub_one_le_natCast_div (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d - 1 ≤ ((a / d : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by
    exact_mod_cast Nat.lt_div_mul_add (a := a) hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

/-- **The rounded numerator against the exact one.** The difference of the rounded-up and the
rounded-down parts of the weight sum is at most the exact numerator plus `2N`: each of the `2N`
roundings loses less than one. For every `N`, `q`, table and node. -/
theorem sinWeightPos_sub_sinWeightNeg_le (N q : ℕ) (word : ℕ → ℕ) (n : ℕ) :
    (sinWeightPos N q word : ℝ) - sinWeightNeg N q word n ≤
      sinWeightExact N q word n + 2 * N := by
  have hd (i : ℕ) : 0 < 4 * (i + 1) ^ 2 - 1 := by
    have : 0 < (i + 1) ^ 2 := by positivity
    omega
  have h1 := sum_le_sum fun i (_ : i ∈ range N) ↦
    natCast_ceilDiv_le (trapezoidDouble N (i + 1) * 2 ^ q) _ (hd i)
  have h2 := sum_le_sum fun i (_ : i ∈ range N) ↦
    sub_one_le_natCast_div
      (trapezoidDouble N (i + 1) * word (2 * (i + 1) * n) * 2 ^ (q - 63)) _ (hd i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_one] at h1 h2
  simp only [sinWeightExact, sinWeightPos, sinWeightNeg, natSum_eq_sum, Nat.cast_add,
    Nat.cast_sum, sub_div, sum_sub_distrib]
  linarith

/-- **The stored bound of a sine weight is at most `2^(q - 60) + 4N` units above the weight.**
For `0 < N` and `63 ≤ q`, under the hypothesis of `quarterSinWeight_le_sinWeightUpper` (the
approximate weight from the stored cosines is within `2 / (N 2^62)` of the weight),
`(sinWeightUpper N q word n - (2^(q - 60) + 4N)) / (N 2^q) ≤ quarterSinWeight N n`. -/
theorem sinWeightUpper_sub_le_quarterSinWeight (N q : ℕ) (hN : 0 < N) (hq : 63 ≤ q)
    (word : ℕ → ℕ) (n : ℕ)
    (h : |quarterSinWeight N n -
      quarterSinWeightApprox N n (fun m ↦ ((word m : ℝ) - 2 ^ 63) / 2 ^ 62)| ≤
        2 / (N * 2 ^ 62)) :
    ((sinWeightUpper N q word n : ℝ) - (2 ^ (q - 60) + 4 * N)) / (N * 2 ^ q) ≤
      quarterSinWeight N n := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (0 : ℝ) < N * 2 ^ q := by positivity
  have htd0 : (0 : ℝ) ≤ trapezoidDouble N n := Nat.cast_nonneg _
  have htd : (trapezoidDouble N n : ℝ) ≤ 2 := by
    have h' : trapezoidDouble N n ≤ 2 := by
      unfold trapezoidDouble
      cases (Nat.beq n 0 || Nat.beq n N) <;> simp
    exact_mod_cast h'
  have hq60 : (2 : ℝ) ^ (q - 60) = 2 * 2 ^ (q - 61) := by
    rw [← pow_succ']
    congr 1
    omega
  have hq61 : (2 : ℝ) / (N * 2 ^ 62) = 2 ^ (q - 61) / (N * 2 ^ q) := by
    rw [div_eq_div_iff (by positivity) (by positivity),
      show (2 : ℝ) ^ q = 2 ^ (q - 61) * 2 ^ 61 by rw [← pow_add]; congr 1; omega]
    ring
  -- the weight against the exact numerator
  have h1 := (abs_le.mp h).1
  rw [quarterSinWeightApprox_eq hN hq, hq61] at h1
  have hb : ((trapezoidDouble N n : ℝ) * sinWeightExact N q word n - 2 ^ (q - 61)) /
      (N * 2 ^ q) ≤ quarterSinWeight N n := by
    rw [sub_div]
    linarith
  have h2 := sinWeightPos_sub_sinWeightNeg_le N q word n
  rcases le_total (sinWeightNeg N q word n) (sinWeightPos N q word) with hle | hle
  · have hsub : ((sinWeightPos N q word - sinWeightNeg N q word n : ℕ) : ℝ) =
        (sinWeightPos N q word : ℝ) - sinWeightNeg N q word n := Nat.cast_sub hle
    have hU : (sinWeightUpper N q word n : ℝ) = trapezoidDouble N n *
        ((sinWeightPos N q word : ℝ) - sinWeightNeg N q word n) + 2 ^ (q - 61) := by
      rw [sinWeightUpper, Nat.cast_add, Nat.cast_mul, hsub, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (trapezoidDouble N n : ℝ) *
        ((sinWeightPos N q word : ℝ) - sinWeightNeg N q word n) ≤
        trapezoidDouble N n * sinWeightExact N q word n + 4 * N := by
      have h4 := mul_le_mul_of_nonneg_left h2 htd0
      have h5 := mul_le_mul_of_nonneg_right htd (by positivity : (0 : ℝ) ≤ 2 * N)
      linarith
    refine le_trans (div_le_div_of_nonneg_right ?_ hK.le) hb
    rw [hU, hq60]
    linarith
  · have hzero : sinWeightPos N q word - sinWeightNeg N q word n = 0 :=
      Nat.sub_eq_zero_of_le hle
    have hU : (sinWeightUpper N q word n : ℝ) = 2 ^ (q - 61) := by
      rw [sinWeightUpper, hzero, Nat.mul_zero, Nat.zero_add, Nat.cast_pow, Nat.cast_ofNat]
    have hneg : ((sinWeightUpper N q word n : ℝ) - (2 ^ (q - 60) + 4 * N)) / (N * 2 ^ q) ≤
        0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hK.le
      rw [hU, hq60]
      have h6 : (0 : ℝ) ≤ 2 ^ (q - 61) := by positivity
      linarith
    exact hneg.trans (quarterSinWeight_pos hN n).le

/-- From an absolute to a relative lower bound: if `(w - e) / K ≤ ω` with `K > 0` and
`e ≤ ρ w`, then `(1 - ρ) (w / K) ≤ ω`. -/
theorem one_sub_mul_le_of_sub_le {w e K ω ρ : ℝ} (hK : 0 < K) (h : (w - e) / K ≤ ω)
    (he : e ≤ ρ * w) : (1 - ρ) * (w / K) ≤ ω := by
  refine le_trans ?_ h
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hK.le

end CAS.Numerics
