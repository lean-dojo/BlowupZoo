/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.RotationIteration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Cosines and sines of multiples of the arctangent of a fraction

## Motivation

A field is a trigonometric sum in `β`, and it has to be evaluated at the nodes
`β = arctan (a / b)` of a grid that is uniform in the radius `tan β`. These angles are not
rational multiples of `π`, so the table `trigPi` does not reach them. How do we get
`cos (k β)` and `sin (k β)` for all `k`, in integers, with a proved error?

## The idea

`cos (arctan (a/b)) = b/√(a² + b²)` and `sin (arctan (a/b)) = a/√(a² + b²)`. One integer square
root `r = ⌊2^(p+2) √(a² + b²)⌋` and two rounded divisions give integers within `1` of
`2^p cos β` and `2^p sin β`: the square root is off by less than one unit in `2^(p+2)`, which
moves the quotient by at most `1/4`, and the rounding by at most `1/2`. The rounded rotation
powers of `RotationIteration` then give `cos (k β)` and `sin (k β)` within `4 k` units.

## Main results

* `arctanTrig p a b r` (definition): the two rounded quotients.
* `abs_arctanTrig_sub_le` (all `p`, all fractions `a/b` with `b > 0`, every `r` that is the
  floor of `2^(p+2) √(a² + b²)`): both are within `1` of `2^p cos (arctan (a/b))` and
  `2^p sin (arctan (a/b))`.
* `rotationIterate_arctan_approx` (the same generality, all `k` with `20 k ≤ 2^p`): the `k`-th
  rounded rotation power from this base is within `4 k` of `2^p cos (k arctan (a/b))` and
  `2^p sin (k arctan (a/b))`.

## Relations

`rotationIterate_arctan_approx` is `rotationIterate_approx` of `RotationIteration` with the base
of `abs_arctanTrig_sub_le`. `trigPi` of `TrigTable` serves the angles `k π/(2N)`; this module
serves the angles `k arctan (a/b)`. The square root `r` is a hypothesis in the form
`r² ≤ 4^(p+2) (a² + b²) < (r+1)²`, so it can be `Nat.sqrt` or a stored number that the kernel
checks with two multiplications.

## What stays open

The packed rows of these values are `rotationRows` with the same base; the slot lemmas of
`RotationIteration` apply unchanged and are not restated here.
-/

@[expose] public section

namespace CAS.Numerics

/-- The rounded quotient `⌊(2n + d)/(2d)⌋` is within `1/2` of `n/d`. -/
private theorem abs_roundDiv_sub_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((2 * n + d) / (2 * d) : ℕ) : ℝ) - (n : ℝ) / d| ≤ 1 / 2 := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((((2 * n + d) / (2 * d) : ℕ) : ℝ)) * (2 * d) ≤ 2 * n + d := by
    exact_mod_cast Nat.div_mul_le_self (2 * n + d) (2 * d)
  have h2 : (2 * (n : ℝ) + d) < (((2 * n + d) / (2 * d) : ℕ) : ℝ) * (2 * d) + 2 * d := by
    exact_mod_cast Nat.lt_div_mul_add (a := 2 * n + d) (b := 2 * d) (by omega)
  have e : (((2 * n + d) / (2 * d) : ℕ) : ℝ) - (n : ℝ) / d =
      ((((2 * n + d) / (2 * d) : ℕ) : ℝ) * (2 * d) - 2 * n) / (2 * d) := by
    field_simp
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- For `0 ≤ x ≤ s` and `r` the floor of `2^(p+2) s`, the rounded quotient
`⌊(2^(2p+3) x + r)/(2r)⌋` is within `1` of `2^p x/s`. -/
private theorem abs_roundDiv_scaled_sub_le {p x r : ℕ} {s : ℝ} (hx : (x : ℝ) ≤ s) (hs : 0 < s)
    (hR1 : (r : ℝ) ≤ 2 ^ (p + 2) * s) (hR2 : 2 ^ (p + 2) * s < (r : ℝ) + 1)
    (hR3 : (2 : ℝ) ^ (p + 2) ≤ r) :
    |(((2 ^ (2 * p + 3) * x + r) / (2 * r) : ℕ) : ℝ) - 2 ^ p * (x / s)| ≤ 1 := by
  set P : ℝ := 2 ^ p with hP
  have hP0 : 0 < P := by positivity
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h4 : (2 : ℝ) ^ (p + 2) = 4 * P := by rw [hP]; ring
  rw [h4] at hR1 hR2 hR3
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hR3
  have hr0 : 0 < r := by exact_mod_cast hrpos
  -- The rounding costs at most `1/2`.
  have h1 := abs_roundDiv_sub_le (2 ^ (2 * p + 2) * x) hr0
  rw [show 2 * (2 ^ (2 * p + 2) * x) = 2 ^ (2 * p + 3) * x by ring] at h1
  have hcast : ((2 ^ (2 * p + 2) * x : ℕ) : ℝ) = 4 * P ^ 2 * x := by
    rw [hP]
    push_cast
    ring
  rw [hcast] at h1
  -- The square root costs at most `1/4`.
  have h2 : |4 * P ^ 2 * x / r - P * (x / s)| ≤ 1 / 4 := by
    have e : 4 * P ^ 2 * x / r - P * (x / s) = (4 * P ^ 2 * x * s - P * x * r) / (r * s) := by
      field_simp
    rw [e, abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hP0.le hx0) (sub_nonneg.mpr hR1), mul_pos hrpos hs]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 4 * P * s - r ≤ 1)
        (mul_nonneg hP0.le hx0), mul_le_mul_of_nonneg_left hx hP0.le,
        mul_le_mul_of_nonneg_right hR3 hs.le]
  calc |(((2 ^ (2 * p + 3) * x + r) / (2 * r) : ℕ) : ℝ) - P * (x / s)|
      ≤ |(((2 ^ (2 * p + 3) * x + r) / (2 * r) : ℕ) : ℝ) - 4 * P ^ 2 * x / r| +
        |4 * P ^ 2 * x / r - P * (x / s)| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + 1 / 4 := add_le_add h1 h2
    _ ≤ 1 := by norm_num

/-- The rounded quotients `⌊(2^(2p+3) b + r)/(2r)⌋` and `⌊(2^(2p+3) a + r)/(2r)⌋`. With `r` the
floor of `2^(p+2) √(a² + b²)` they approximate `2^p cos (arctan (a/b))` and
`2^p sin (arctan (a/b))` (`abs_arctanTrig_sub_le`). -/
def arctanTrig (p a b r : ℕ) : ℕ × ℕ :=
  ((2 ^ (2 * p + 3) * b + r) / (2 * r), (2 ^ (2 * p + 3) * a + r) / (2 * r))

/-- **Cosine and sine of the arctangent of a fraction, in integers.** For `b > 0` and `r` with
`r² ≤ 4^(p+2) (a² + b²) < (r+1)²`, the two numbers of `arctanTrig p a b r` are within `1` of
`2^p cos (arctan (a/b))` and `2^p sin (arctan (a/b))`. -/
theorem abs_arctanTrig_sub_le {p a b r : ℕ} (hb : 0 < b)
    (hr : r ^ 2 ≤ 4 ^ (p + 2) * (a ^ 2 + b ^ 2))
    (hr' : 4 ^ (p + 2) * (a ^ 2 + b ^ 2) < (r + 1) ^ 2) :
    |((arctanTrig p a b r).1 : ℝ) - 2 ^ p * Real.cos (Real.arctan (a / b))| ≤ 1 ∧
      |((arctanTrig p a b r).2 : ℝ) - 2 ^ p * Real.sin (Real.arctan (a / b))| ≤ 1 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set S : ℝ := (a : ℝ) ^ 2 + (b : ℝ) ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set s : ℝ := √S with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hS0
  have hss : s ^ 2 = S := Real.sq_sqrt hS0.le
  have hbs : (b : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by rw [hS]; nlinarith [sq_nonneg (a : ℝ)])
  have has : (a : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by rw [hS]; nlinarith [sq_nonneg (b : ℝ)])
  have h1s : (1 : ℝ) ≤ s := (by exact_mod_cast hb : (1 : ℝ) ≤ b).trans hbs
  -- `r` is the floor of `2^(p+2) s`.
  have hsq : ((2 : ℝ) ^ (p + 2) * s) ^ 2 = 4 ^ (p + 2) * S := by
    rw [mul_pow, hss, ← pow_mul, mul_comm (p + 2) 2, pow_mul]
    norm_num
  have hR1 : (r : ℝ) ≤ 2 ^ (p + 2) * s := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg r) (by positivity) two_ne_zero).mp ?_
    rw [hsq, hS]
    exact_mod_cast hr
  have hR2 : 2 ^ (p + 2) * s < (r : ℝ) + 1 := by
    refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [hsq, hS]
    exact_mod_cast hr'
  have hR3 : (2 : ℝ) ^ (p + 2) ≤ r := by
    have h : (2 : ℝ) ^ (p + 2) < (r : ℝ) + 1 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) h1s) hR2
    have h' : 2 ^ (p + 2) < r + 1 := by exact_mod_cast h
    exact_mod_cast Nat.lt_succ_iff.mp h'
  -- The cosine and the sine of the arctangent.
  have hroot : √(1 + ((a : ℝ) / b) ^ 2) = s / b := by
    rw [show 1 + ((a : ℝ) / b) ^ 2 = S / (b : ℝ) ^ 2 by rw [hS]; field_simp; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hb0.le]
  have hcos : Real.cos (Real.arctan (a / b)) = b / s := by
    rw [Real.cos_arctan, hroot, one_div, inv_div]
  have hsin : Real.sin (Real.arctan (a / b)) = a / s := by
    rw [Real.sin_arctan, hroot]
    field_simp
  rw [hcos, hsin]
  exact ⟨abs_roundDiv_scaled_sub_le hbs hs0 hR1 hR2 hR3,
    abs_roundDiv_scaled_sub_le has hs0 hR1 hR2 hR3⟩

/-- **Rounded rotation powers at the arctangent of a fraction.** Let `B = 2^(p+2)` be the bias,
`b > 0`, `r` the floor of `2^(p+2) √(a² + b²)`, and `(U, V) = arctanTrig p a b r`. For every `k`
with `20 k ≤ 2^p`, the `k`-th rounded rotation power from the base `(U + B, V + B)`, with the
bias removed, is within `4 k` of `2^p cos (k arctan (a/b))` and `2^p sin (k arctan (a/b))`, and
both biased coordinates are below `2 B`. -/
theorem rotationIterate_arctan_approx {p a b r : ℕ} (hb : 0 < b)
    (hr : r ^ 2 ≤ 4 ^ (p + 2) * (a ^ 2 + b ^ 2))
    (hr' : 4 ^ (p + 2) * (a ^ 2 + b ^ 2) < (r + 1) ^ 2) {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p (2 ^ (p + 2)) ((arctanTrig p a b r).1 + 2 ^ (p + 2))
          ((arctanTrig p a b r).2 + 2 ^ (p + 2)) k).1 : ℝ) - (2 ^ (p + 2) : ℕ) -
        2 ^ p * Real.cos (k * Real.arctan (a / b))| ≤ 4 * k ∧
      |((rotationIterate p (2 ^ (p + 2)) ((arctanTrig p a b r).1 + 2 ^ (p + 2))
          ((arctanTrig p a b r).2 + 2 ^ (p + 2)) k).2 : ℝ) - (2 ^ (p + 2) : ℕ) -
        2 ^ p * Real.sin (k * Real.arctan (a / b))| ≤ 4 * k ∧
      (rotationIterate p (2 ^ (p + 2)) ((arctanTrig p a b r).1 + 2 ^ (p + 2))
        ((arctanTrig p a b r).2 + 2 ^ (p + 2)) k).1 < 2 * 2 ^ (p + 2) ∧
      (rotationIterate p (2 ^ (p + 2)) ((arctanTrig p a b r).1 + 2 ^ (p + 2))
        ((arctanTrig p a b r).2 + 2 ^ (p + 2)) k).2 < 2 * 2 ^ (p + 2) := by
  obtain ⟨hU, hV⟩ := abs_arctanTrig_sub_le hb hr hr'
  refine rotationIterate_approx rfl ?_ ?_ hk
  · rw [Nat.cast_add, add_sub_cancel_right]
    exact hU
  · rw [Nat.cast_add, add_sub_cancel_right]
    exact hV

end CAS.Numerics
