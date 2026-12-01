/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offset words of fixed-point numbers, and words side by side

## Motivation

The stored trigonometric tables hold a number `t` of `[-1, 1]` as the 64-bit word
`2^63 + round (2^62 t)`, and their readers decode a word `W` as `(W - 2^63) / 2^62`. A kernel
program that computes `t` itself has it as a natural number with a bias on a finer binary grid.
Which word does it store, how far is the decoded word from `t`, and how are the words of a
table put side by side so that a read of a slot returns each of them?

## The idea

A natural number `x` near `2^(s+64) + 2^(s+62) t` is a slot of width `s + 65` with the bias
`2^(s+64)`. `roundSlotBiased` rounds it by `s` bits to a slot of width `64` with the bias
`2^63`: this is `2^63 + round (2^62 t)`, the offset word. The rounding moves the number by at
most half a unit of `2^-62`, and an error `E` of `x` is `E / 2^s` units more. So for
`E ≤ 2^(s-1)` the decoded word is within one unit of `t`. For `|t| ≤ 1` the word is at most
`2^63 + 2^62 + 1`, so it fits `64` bits, and the natural subtraction inside `roundSlotBiased`
does not truncate, because `x ≥ 2^(s+63)`.

Two entries below `2^w` are put side by side as `a + b 2^w`, and four as two such pairs of
width `2w`. A read of the slot `0` or `1` of a pair divides by `1` or by `2^w` and reduces
modulo `2^w`; the four slots of a block of two pairs are slots of its two halves.

## Main results

* `wordPair`, `wordQuad` (definitions), `wordPair_eq`, `slot_zero_wordPair`,
  `slot_one_wordPair`, `wordPair_lt`, `slot_wordQuad` (scope: all widths, all entries below
  `2^w`): the slots of two and of four entries side by side, and their sizes.
* `offsetWord` (definition), `offsetWord_spec` (scope: all shifts `s ≥ 1`, all natural numbers
  `x` within `E ≤ 2^(s-1)` of `2^(s+64) + 2^(s+62) t`, all `|t| ≤ 1`): the offset word is below
  `2^64` and decodes to a number within `2^-62` of `t`.

## Relations

`offsetWord s x` is `roundSlotBiased (s + 65) 64 s x`, and `offsetWord_spec` is
`abs_roundSlotBiased_sub_le` (`CAS/Numerics/PackedRounding.lean`) with its hypothesis proved
from the size of `x`. `roundSlotBiased_fits` of that module asks `|x - bias| < 2^(s+b)` with
`b + 1 < 64`, which excludes `t = 1`; the fit is proved here from the bound of the word.
`abs_roundShift_sub_le_one` (`CAS/Numerics/TrigTable.lean`) is the same statement for integers
without a bias. The slots of a pair are the case `m = 1` of `slot_add_mul_pow` with
`slot_of_lt`, and the four slots are `slot_slot_mul` with `q = 2`
(`CAS/Numerics/PackedSlots.lean`). The decoding is that of `offsetWordValue`
(`CAS/Numerics/TrigTableWords.lean`). BlowupZoo uses the module for the words of `cos (kβ)`,
`sin (kβ)` at the nodes of a ball rule
(`NavierStokes/Nonuniqueness/Exact/OddBall/NodeWords.lean`).

## What stays open

The statement is for the output width `64` and the grid `2^-62` of the stored tables. Rows of
more than four entries side by side are `packSlots`.
-/

@[expose] public section

namespace CAS.Numerics

/-! ### Entries side by side -/

/-- Two entries of `w` bits side by side: `a` in the slot `0` of width `w` and `b` in the slot
`1`. -/
def wordPair (w a b : ℕ) : ℕ := Nat.add a (Nat.shiftLeft b w)

/-- Four entries of `w` bits side by side, in the slots `0` to `3` of width `w`: the pair of
`a`, `b` and the pair of `c`, `d` as two entries of `2w` bits. -/
def wordQuad (w a b c d : ℕ) : ℕ := wordPair (Nat.mul w 2) (wordPair w a b) (wordPair w c d)

/-- `wordPair w a b` is `a + b 2^w`, for all natural numbers. -/
theorem wordPair_eq (w a b : ℕ) : wordPair w a b = a + b * 2 ^ w := by
  unfold wordPair
  exact congrArg (Nat.add a) (Nat.shiftLeft_eq b w)

/-- **The slot `0` of a pair** is its first entry, for every width `w`, every first entry
below `2^w` and every second entry. -/
theorem slot_zero_wordPair {w a : ℕ} (ha : a < 2 ^ w) (b : ℕ) :
    slot w 0 (wordPair w a b) = a := by
  rw [wordPair_eq, slot_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- **The slot `1` of a pair** is its second entry, for every width `w` and all entries below
`2^w`. -/
theorem slot_one_wordPair {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    slot w 1 (wordPair w a b) = b := by
  rw [wordPair_eq, slot_eq, Nat.mul_one, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hb]

/-- A pair of entries below `2^w` is below `2^(2w)`, for every width `w`. -/
theorem wordPair_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    wordPair w a b < 2 ^ (w * 2) := by
  rw [wordPair_eq, Nat.mul_two w, Nat.pow_add]
  calc a + b * 2 ^ w < 2 ^ w + b * 2 ^ w := Nat.add_lt_add_right ha _
    _ = (b + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) (show b + 1 ≤ 2 ^ w from hb)

/-- **The four slots of two pairs side by side.** For every width `w` and all entries `a`, `b`,
`c`, `d` below `2^w`: the slots `0`, `1`, `2`, `3` of width `w` of `wordQuad w a b c d` are
`a`, `b`, `c`, `d`, and the block is below `2^(4w)`. A slot of width `2w` holds two slots of
width `w` (`slot_slot_mul`). -/
theorem slot_wordQuad {w a b c d : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w)
    (hd : d < 2 ^ w) :
    slot w 0 (wordQuad w a b c d) = a ∧ slot w 1 (wordQuad w a b c d) = b ∧
      slot w 2 (wordQuad w a b c d) = c ∧ slot w 3 (wordQuad w a b c d) = d ∧
      wordQuad w a b c d < 2 ^ (w * 4) := by
  have hp : wordPair w a b < 2 ^ (w * 2) := wordPair_lt ha hb
  have hq : wordPair w c d < 2 ^ (w * 2) := wordPair_lt hc hd
  have hdef : wordQuad w a b c d = wordPair (w * 2) (wordPair w a b) (wordPair w c d) := rfl
  have h0 : slot (w * 2) 0 (wordQuad w a b c d) = wordPair w a b := by
    rw [hdef]
    exact slot_zero_wordPair hp _
  have h1 : slot (w * 2) 1 (wordQuad w a b c d) = wordPair w c d := by
    rw [hdef]
    exact slot_one_wordPair hp hq
  have e0 : slot w 0 (wordQuad w a b c d) = slot w 0 (slot (w * 2) 0 (wordQuad w a b c d)) :=
    (slot_slot_mul (q := 2) (i := 0) (by norm_num : 0 < 2) _).symm
  have e1 : slot w 1 (wordQuad w a b c d) = slot w 1 (slot (w * 2) 0 (wordQuad w a b c d)) :=
    (slot_slot_mul (q := 2) (i := 0) (by norm_num : 1 < 2) _).symm
  have e2 : slot w 2 (wordQuad w a b c d) = slot w 0 (slot (w * 2) 1 (wordQuad w a b c d)) :=
    (slot_slot_mul (q := 2) (i := 1) (by norm_num : 0 < 2) _).symm
  have e3 : slot w 3 (wordQuad w a b c d) = slot w 1 (slot (w * 2) 1 (wordQuad w a b c d)) :=
    (slot_slot_mul (q := 2) (i := 1) (by norm_num : 1 < 2) _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, h0]
    exact slot_zero_wordPair ha b
  · rw [e1, h0]
    exact slot_one_wordPair ha hb
  · rw [e2, h1]
    exact slot_zero_wordPair hc d
  · rw [e3, h1]
    exact slot_one_wordPair hc hd
  · rw [hdef, show w * 4 = w * 2 * 2 by omega]
    exact wordPair_lt hp hq

/-! ### The offset word of a biased number -/

/-- The offset word of a biased number on a finer grid: for `x = 2^(s+64) + 2^(s+62) t` the
word `2^63 + round (2^62 t)`, ties upward. It is `roundSlotBiased` from the width `s + 65`,
whose bias is `2^(s+64)`, to the width `64`, whose bias is `2^63`, by a shift of `s` bits. -/
def offsetWord (s x : ℕ) : ℕ := roundSlotBiased (Nat.add s 65) 64 s x

/-- The size of a biased number, in real numbers: if `x` is within `E ≤ H` of
`P 2^64 + P 2^62 t` with `|t| ≤ 1` and `P > 0`, then `2^63 P ≤ x + H`. -/
private theorem offsetWord_lower {P H x t E : ℝ} (hP : 0 < P) (ht : |t| ≤ 1) (hE : E ≤ H)
    (hx : |x - P * 2 ^ 64 - P * 2 ^ 62 * t| ≤ E) : 2 ^ 63 * P ≤ x + H := by
  obtain ⟨hx1, -⟩ := abs_le.mp hx
  obtain ⟨ht1, -⟩ := abs_le.mp ht
  have h := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hP.le (by positivity : (0 : ℝ) ≤ 2 ^ 62))
  linarith

/-- The rounding of a biased number, in real numbers: if `P = 2 H > 0`, `x` is within `E ≤ H`
of `P 2^64 + P 2^62 t` with `|t| ≤ 1`, and `W` is within `1/2` of
`2^63 + (x - P 2^64) / P`, then `W < 2^64` and `(W - 2^63) / 2^62` is within `2^-62` of
`t`. -/
private theorem offsetWord_arith {P H x W t E : ℝ} (hPH : P = 2 * H) (hH : 0 < H)
    (ht : |t| ≤ 1) (hE : E ≤ H) (hx : |x - P * 2 ^ 64 - P * 2 ^ 62 * t| ≤ E)
    (hW : |W - 2 ^ 63 - (x - P * 2 ^ 64) / P| ≤ 1 / 2) :
    W < 2 ^ 64 ∧ |(W - 2 ^ 63) / 2 ^ 62 - t| ≤ 1 / 2 ^ 62 := by
  have hP : 0 < P := by linarith
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hW1, hW2⟩ := abs_le.mp hW
  obtain ⟨-, ht2⟩ := abs_le.mp ht
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (x - P * 2 ^ 64) / P := ⟨_, rfl⟩
  rw [← hq] at hW1 hW2
  have hqP : q * P = x - P * 2 ^ 64 := by rw [hq, div_mul_cancel₀ _ hP.ne']
  have hr1 : -(1 / 2) ≤ q - 2 ^ 62 * t :=
    le_of_mul_le_mul_right (by linarith : -(1 / 2) * P ≤ (q - 2 ^ 62 * t) * P) hP
  have hr2 : q - 2 ^ 62 * t ≤ 1 / 2 :=
    le_of_mul_le_mul_right (by linarith : (q - 2 ^ 62 * t) * P ≤ 1 / 2 * P) hP
  have hW3 : |W - 2 ^ 63 - 2 ^ 62 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h62 : (2 : ℝ) ^ 62 ≠ 0 := by positivity
  refine ⟨by linarith [(abs_le.mp hW3).2], ?_⟩
  have e : (W - 2 ^ 63) / 2 ^ 62 - t = (W - 2 ^ 63 - 2 ^ 62 * t) / 2 ^ 62 := by
    rw [eq_div_iff h62, sub_mul, div_mul_cancel₀ _ h62]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  exact div_le_div_of_nonneg_right hW3 (by positivity)

/-- **An offset word fits 64 bits and decodes to a number within one unit of its value.** Let
`s ≥ 1`, `|t| ≤ 1`, and let the natural number `x` be within `E ≤ 2^(s-1)` of
`2^(s+64) + 2^(s+62) t`. Then `offsetWord s x < 2^64`, and `(offsetWord s x - 2^63) / 2^62` is
within `2^-62` of `t`: half a unit for the rounding and `E / 2^s ≤ 1/2` for the error of `x`.
For all such `s`, `x`, `t`, `E`. -/
theorem offsetWord_spec {s x : ℕ} {t E : ℝ} (hs : 1 ≤ s) (ht : |t| ≤ 1)
    (hE : E ≤ 2 ^ (s - 1)) (hx : |(x : ℝ) - 2 ^ (s + 64) - 2 ^ (s + 62) * t| ≤ E) :
    offsetWord s x < 2 ^ 64 ∧ |((offsetWord s x : ℝ) - 2 ^ 63) / 2 ^ 62 - t| ≤ 1 / 2 ^ 62 := by
  have hS : (0 : ℝ) < 2 ^ s := by positivity
  have hH : (0 : ℝ) < 2 ^ (s - 1) := by positivity
  have hhalf : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have e64 : (2 : ℝ) ^ (s + 64) = 2 ^ s * 2 ^ 64 := pow_add 2 s 64
  have e62 : (2 : ℝ) ^ (s + 62) = 2 ^ s * 2 ^ 62 := pow_add 2 s 62
  rw [e64, e62] at hx
  have hxN : 2 ^ 63 * 2 ^ s ≤ x + 2 ^ (s - 1) := by
    exact_mod_cast offsetWord_lower hS ht hE hx
  have hb : slotBias (s + 65) >>> s = 2 ^ 64 := by
    rw [show slotBias (s + 65) = 2 ^ (s + 64) from slotBias_succ (s + 64),
      Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
  have hlo : slotBias (s + 65) >>> s ≤ (x + 2 ^ (s - 1)) / 2 ^ s + slotBias 64 := by
    have hq : 2 ^ 63 ≤ (x + 2 ^ (s - 1)) / 2 ^ s :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hxN
    rw [hb, show slotBias 64 = 2 ^ 63 from slotBias_succ 63]
    omega
  have hW := abs_roundSlotBiased_sub_le (o := 64) hs (by omega : s < s + 65) hlo
  rw [Int.cast_natCast, Int.cast_natCast, show slotBias 64 = 2 ^ 63 from slotBias_succ 63,
    show slotBias (s + 65) = 2 ^ (s + 64) from slotBias_succ (s + 64), Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, e64] at hW
  obtain ⟨hlt, hnear⟩ := offsetWord_arith hhalf hH ht hE hx hW
  have hdef : offsetWord s x = roundSlotBiased (s + 65) 64 s x := rfl
  rw [hdef]
  exact ⟨by exact_mod_cast hlt, hnear⟩

end CAS.Numerics
