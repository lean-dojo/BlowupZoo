/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSignedRows
public import CAS.Numerics.TrigFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dividing a signed row by a power of two with a rounding that is odd

## Motivation

A kernel program that divides a signed packed row by `2 ^ s` rounds every slot. Rounding half
up, `c ↦ ⌊(c + 2^(s-1)) / 2^s⌋`, does not commute with the sign: `2^(s-1)` goes to `1` and
`-2^(s-1)` goes to `0`. So a row that is antisymmetric about its middle slot is not
antisymmetric after the division. Which rounding of a packed row commutes with the sign, and
how far is it from the quotient?

## The idea

Round `c` and `-c` half up by `s + 1` bits and subtract:
`⌊(c + 2^s) / 2^(s+1)⌋ - ⌊(-c + 2^s) / 2^(s+1)⌋`. Exchanging `c` and `-c` exchanges the two
terms, so the result is odd in `c`. Each floor is within `1` below its argument, and the two
arguments differ by `c / 2^s`, so the result is strictly within one unit of `c / 2^s`. On a
packed row the two roundings are `zRound` of the row and of its negative.

## Main results

* `oddShift s c` (definition): `⌊(c + 2^s) / 2^(s+1)⌋ - ⌊(-c + 2^s) / 2^(s+1)⌋`.
* `oddShift_neg`, `oddShift_zero` (scope: all `s`, all integers `c`): the rounding is odd.
* `abs_oddShift_sub_lt` (all `s`, `c`): `|oddShift s c - c / 2^s| < 1`.
* `abs_oddShift_le` (all `s`, `c`): `|oddShift s c| ≤ |c|`.
* `zRound_succ_zPack` (all widths `W ≥ s + 2`, lengths, entries with `|c q| + 2^s < 2^(W-1)`):
  `zRound W n (s + 1)` of a packed row is the row of the entries `⌊(c q + 2^s) / 2^(s+1)⌋`.
* `zRound_sub_zRound_neg` (the same scope): `zRound W n (s + 1)` of a packed row minus
  `zRound W n (s + 1)` of its negative is the packed row of the entries `oddShift s (c q)`.

## Relations

`zRound_zPack`, `zPack_neg`, `zPack_sub` (`CAS/Numerics/PackedSignedRows.lean`). The half up
rounding of one integer is `roundShift` with `abs_roundShift_sub_le`
(`CAS/Numerics/IntegerRounding.lean`, `TrigTable.lean`). Used for the entry rows of a node
kernel that runs on fields divided by `2^s`
(`NavierStokes/Nonuniqueness/ExactCert/OddBall/Programs.lean` in BlowupZoo, `scaledEntryRow`).

## What stays open

The constant `1` cannot be improved, and the rounding is not to the nearest integer: a
quotient `c / 2^s` strictly between `2k - 1` and `2k + 1` goes to the even integer `2k`, and an
odd integer goes to itself. That description of the values is not stated here. A rounding
that is odd and within `1/2` (half away from zero) is not a difference of two `zRound`.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The quotient `c / 2 ^ s` rounded to an integer by a rule that is odd in `c`**: `c` rounded
half up by `s + 1` bits minus `-c` rounded half up by `s + 1` bits,
`⌊(c + 2^s) / 2^(s+1)⌋ - ⌊(-c + 2^s) / 2^(s+1)⌋`. -/
def oddShift (s : ℕ) (c : ℤ) : ℤ := (c + 2 ^ s) / 2 ^ (s + 1) - (-c + 2 ^ s) / 2 ^ (s + 1)

/-- The rounding `oddShift` is odd: `-c` goes to minus the image of `c`. -/
theorem oddShift_neg (s : ℕ) (c : ℤ) : oddShift s (-c) = -oddShift s c := by
  unfold oddShift
  rw [neg_neg, neg_sub]

/-- The rounding `oddShift` of zero is zero. -/
theorem oddShift_zero (s : ℕ) : oddShift s 0 = 0 := by
  have h := oddShift_neg s 0
  rw [neg_zero] at h
  omega

/-- **The odd rounding is strictly within one unit of the quotient**:
`|oddShift s c - c / 2^s| < 1` for every integer `c`. Each of the two floors is within one unit
below its argument, and the arguments differ by `c / 2^s`. -/
theorem abs_oddShift_sub_lt (s : ℕ) (c : ℤ) : |(oddShift s c : ℝ) - c / 2 ^ s| < 1 := by
  have hD : (0 : ℤ) < 2 ^ (s + 1) := by positivity
  have h1 := Int.ediv_mul_le (c + 2 ^ s) hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (c + 2 ^ s) hD
  have h3 := Int.ediv_mul_le (-c + 2 ^ s) hD.ne'
  have h4 := Int.lt_ediv_add_one_mul_self (-c + 2 ^ s) hD
  unfold oddShift
  generalize (c + 2 ^ s) / 2 ^ (s + 1) = a at h1 h2 ⊢
  generalize (-c + 2 ^ s) / 2 ^ (s + 1) = b at h3 h4 ⊢
  have hP : (0 : ℝ) < 2 ^ s := by positivity
  have h1' : (a : ℝ) * (2 ^ s * 2) ≤ c + 2 ^ s := by
    rw [← pow_succ]
    exact_mod_cast h1
  have h2' : (c : ℝ) + 2 ^ s < (a + 1) * (2 ^ s * 2) := by
    rw [← pow_succ]
    exact_mod_cast h2
  have h3' : (b : ℝ) * (2 ^ s * 2) ≤ -c + 2 ^ s := by
    rw [← pow_succ]
    exact_mod_cast h3
  have h4' : -(c : ℝ) + 2 ^ s < (b + 1) * (2 ^ s * 2) := by
    rw [← pow_succ]
    exact_mod_cast h4
  have hkey : |((a : ℝ) - b) * 2 ^ s - c| < 2 ^ s := by
    rw [abs_lt]
    constructor <;> nlinarith
  have heq : (a : ℝ) - b - c / 2 ^ s = (((a : ℝ) - b) * 2 ^ s - c) / 2 ^ s := by
    rw [sub_div, mul_div_assoc, div_self hP.ne', mul_one]
  rw [Int.cast_sub, heq, abs_div, abs_of_pos hP, div_lt_one hP]
  exact hkey

/-- The odd rounding does not increase the absolute value: `|oddShift s c| ≤ |c|`. It is an
integer strictly within one unit of `c / 2^s`. -/
theorem abs_oddShift_le (s : ℕ) (c : ℤ) : |oddShift s c| ≤ |c| := by
  have h := abs_oddShift_sub_lt s c
  have hP : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hc : |(c : ℝ) / 2 ^ s| ≤ |(c : ℝ)| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
    exact div_le_self (abs_nonneg _) hP
  have h1 : |(oddShift s c : ℝ)| < |(c : ℝ)| + 1 := by
    have h2 := abs_sub_abs_le_abs_sub (oddShift s c : ℝ) ((c : ℝ) / 2 ^ s)
    linarith
  have h3 : |oddShift s c| < |c| + 1 := by exact_mod_cast h1
  exact Int.lt_add_one_iff.mp h3

/-- **Rounding every entry half up by `s + 1` bits.** If `s + 2 ≤ W` and every entry satisfies
`|c q| + 2 ^ s < 2 ^ (W - 1)`, then `zRound W n (s + 1)` of the row of `c` is the row of the
entries `(c q + 2 ^ s) / 2 ^ (s + 1)`, in integer division. It is `zRound_zPack` with the size
condition in a form that `c` and `-c` satisfy together. -/
theorem zRound_succ_zPack {W n s : ℕ} (hsW : s + 2 ≤ W) {c : ℕ → ℤ}
    (h : ∀ q < n, |c q| + 2 ^ s < 2 ^ (W - 1)) :
    zRound W n (s + 1) (zPack W n c) = zPack W n fun q ↦ (c q + 2 ^ s) / 2 ^ (s + 1) := by
  have h' : ∀ q < n, -2 ^ (W - 1) ≤ c q ∧ c q + 2 ^ (s + 1 - 1) < 2 ^ (W - 1) := fun q hq ↦ by
    have hq' := h q hq
    have habs := abs_le.mp (le_refl |c q|)
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    rw [Nat.add_sub_cancel]
    constructor <;> linarith [habs.1, habs.2]
  rw [zRound_zPack (by omega) h', Nat.add_sub_cancel]

/-- **Dividing a packed row by `2 ^ s` with the odd rounding.** If `s + 2 ≤ W` and every entry
satisfies `|c q| + 2 ^ s < 2 ^ (W - 1)`, then `zRound W n (s + 1)` of the row of `c` minus
`zRound W n (s + 1)` of the negated row is the row of the entries `oddShift s (c q)`. -/
theorem zRound_sub_zRound_neg {W n s : ℕ} (hsW : s + 2 ≤ W) {c : ℕ → ℤ}
    (h : ∀ q < n, |c q| + 2 ^ s < 2 ^ (W - 1)) :
    zRound W n (s + 1) (zPack W n c) - zRound W n (s + 1) (-zPack W n c) =
      zPack W n fun q ↦ oddShift s (c q) := by
  have hneg : ∀ q < n, |-c q| + 2 ^ s < 2 ^ (W - 1) := fun q hq ↦ by
    rw [abs_neg]
    exact h q hq
  rw [zPack_neg, zRound_succ_zPack hsW h, zRound_succ_zPack hsW hneg, zPack_sub]
  rfl

end CAS.Numerics
