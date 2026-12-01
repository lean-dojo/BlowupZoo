/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.TrigFixedPoint

/-!
# A quotient of natural numbers rounded to the nearest integer

## Motivation

A kernel program that stores a rational number `a / (2b)` on an integer grid computes
`(a + b) / (2b)` in the natural numbers. How far is that integer from the rational number, and
how large can it be?

## The idea

The division with remainder of `a + b` by `2b` leaves a remainder between `0` and `2b`, so the
quotient is between `a / (2b) - 1/2` and `a / (2b) + 1/2`.

## Main results

* `abs_div_two_mul_sub_round_le` (scope: all natural `a`, all `b > 0`): the quotient
  `(a + b) / (2b)` is within `1/2` of `a / (2b)`.
* `add_div_two_mul_le` (all natural `a`, `b`, `m` with `a ≤ 2bm`): it is at most `m + 1`.

## Relations

The case of an even numerator `a = 2n` is the private `abs_roundDiv_sub_le` of
`ArctanRotation.lean` in this folder, which can be derived from the statement here. Mathlib's
`abs_sub_round` is the same fact for `round` of an element of a field. Used for the integer
matrix of the swirl in the mass rows of a stored odd field
(`NavierStokes/Nonuniqueness/Exact/OddFields/AngularMatrix.lean` in BlowupZoo).

## What stays open

Rounding up and rounding down have no statement here.
-/

@[expose] public section

namespace CAS.Numerics

/-- A quotient rounded to the nearest integer, `(a + b) / (2b)`, is at most `m + 1` when
`a ≤ 2bm`. The numerator is then at most `2b (m + 1)`. -/
theorem add_div_two_mul_le {a b m : ℕ} (h : a ≤ 2 * b * m) : (a + b) / (2 * b) ≤ m + 1 := by
  refine Nat.div_le_of_le_mul ?_
  have e : 2 * b * (m + 1) = 2 * b * m + 2 * b := by ring
  rw [e]
  omega

/-- **Rounding to the nearest integer.** The quotient `(a + b) / (2b)` of natural numbers is
within `1/2` of `a / (2b)`, for `b > 0`. The remainder of the division is between `0` and
`2b`. -/
theorem abs_div_two_mul_sub_round_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    |(a : ℝ) / (2 * b) - (((a + b) / (2 * b) : ℕ) : ℝ)| ≤ 1 / 2 := by
  have hB : (0 : ℝ) < 2 * (b : ℝ) := mul_pos two_pos (by exact_mod_cast hb)
  have h1 : (((a + b) / (2 * b) : ℕ) : ℝ) * (2 * b) ≤ a + b := by
    exact_mod_cast Nat.div_mul_le_self (a + b) (2 * b)
  have h2 : (a : ℝ) + b < (((a + b) / (2 * b) : ℕ) : ℝ) * (2 * b) + 2 * b := by
    exact_mod_cast Nat.lt_div_mul_add (a := a + b) (b := 2 * b) (by omega)
  have e : (a : ℝ) / (2 * b) - (((a + b) / (2 * b) : ℕ) : ℝ) =
      ((a : ℝ) - (((a + b) / (2 * b) : ℕ) : ℝ) * (2 * b)) / (2 * b) := by
    rw [eq_div_iff hB.ne', sub_mul, div_mul_cancel₀ _ hB.ne']
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hB]
    linarith
  · rw [div_le_iff₀ hB]
    linarith

end CAS.Numerics
