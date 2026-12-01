/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.FractionRotation
public import CAS.Numerics.TrigFixedPoint

/-!
# Cosines and sines of the multiples of an angle known within a tolerance

## Motivation

A trigonometric basis is needed at an angle `x` that is neither a rational multiple of `π` nor
the arctangent of a fraction, for example `x = (π/2) c tan β` at a node `β`. All that is known
is a fixed-point number `X/2^p` within `τ` of `x`. How do we get `cos (k x)` and `sin (k x)` for
all `k`, in integers, with a proved error?

## The idea

Take the Taylor sums of cosine and sine at `X/2^p` as the base of the rounded rotation. They
are within `δ₀ = 2 (d + 1) + 2^p/(d + 1)! + 2^p τ` of `2^p (cos x, sin x)`: the first two terms
are the error of the sums and the last is the Lipschitz bound. The base is within `1` of
`2^p (cos φ, sin φ)` for its own angle `φ` when its modulus is within `2^p` of `4^p`, and its
first rounded power is within `4` of the same point. So the first power is within `δ₀ + 5` of
`2^p (cos x, sin x)`, and the theorem on fractions of an angle with `N = 1` gives the `k`-th
power within `13 k + (9/4)(δ₀ + 5) k` of `2^p (cos (k x), sin (k x))`.

## Main results

* `abs_trigTaylor_sub_le` (all `p`, `d`, all `X ≤ 2^p`, all real `x` within `τ` of `X/2^p`):
  the two Taylor sums are within `δ₀` of `2^p cos x` and `2^p sin x`.
* `rotationIterate_base_approx` (all bases with modulus within `2^p` of `4^p` and coordinates
  within `δ₀` of `2^p (cos x, sin x)`, all `x ∈ [0, 3]`, all `k` with `20 k ≤ 2^p`): the bound
  `13 k + (9/4)(δ₀ + 5) k` for the rounded rotation powers.
* `rotationIterate_taylor_approx` (the same, for the base of the Taylor sums at the scale
  `2^p`): the hypotheses on the base are comparisons of natural numbers and two equations of
  integers.
* `abs_halfPi_mul_tan_sub_le` (all `p`, all fractions `a/q`, all `β` with fixed-point cosine
  and sine `C > e`, `S ≥ e` known within `e`): `(π/2) (a/q) tan β` is within `τ` of `X/2^p` as
  soon as two rational bounds built from `C`, `S`, `e` and `piFixed p` are.

## Relations

Uses `abs_trigTaylorCos_sub_le` and `abs_trigTaylorSin_sub_le` of `TrigFixedPoint`,
`rotationIterate_approx` of `RotationIteration`, and `abs_sub_cos_arctan_le` and
`rotationIterate_fraction_approx` of `FractionRotation`. `rotationIterate_arctan_approx` of
`ArctanRotation` is the case of an angle `arctan (a/b)`, where the base is exact to one unit.

## What stays open

The Taylor sums need `X ≤ 2^p`, so the angle is at most `1`; a larger angle is reached as a
multiple of its half or quarter. The condition on the modulus of the base asks for about half a
unit in the radial direction, which the floored Taylor sums need not have, and which rounding
alone does not give either. No theorem here produces a base that always passes: a certificate
tries another fixed-point value of the angle inside its enclosure. For
`x = (π/2) (a/q) tan β` the enclosure `X`, `τ` comes from `abs_halfPi_mul_tan_sub_le`.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The Taylor sums at an angle known within a tolerance.** For `X ≤ 2^p` and a real `x`
within `τ` of `X/2^p`, the fixed-point Taylor sums of cosine and sine at `X/2^p` are within
`2 (d + 1) + 2^p/(d + 1)! + 2^p τ` of `2^p cos x` and `2^p sin x`. -/
theorem abs_trigTaylor_sub_le {p X d : ℕ} {x τ : ℝ} (hX : X ≤ 2 ^ p)
    (hx : |x - (X : ℝ) / 2 ^ p| ≤ τ) :
    |(trigTaylorCos (2 ^ p) X d : ℝ) - 2 ^ p * Real.cos x| ≤
        2 * (d + 1) + 2 ^ p / (d + 1).factorial + 2 ^ p * τ ∧
      |(trigTaylorSin (2 ^ p) X d : ℝ) - 2 ^ p * Real.sin x| ≤
        2 * (d + 1) + 2 ^ p / (d + 1).factorial + 2 ^ p * τ := by
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hc := abs_trigTaylorCos_sub_le p X d hX
  have hs := abs_trigTaylorSin_sub_le p X d hX
  have hx' : |(X : ℝ) / 2 ^ p - x| ≤ τ := by rwa [abs_sub_comm]
  have hlc : |2 ^ p * Real.cos ((X : ℝ) / 2 ^ p) - 2 ^ p * Real.cos x| ≤ 2 ^ p * τ := by
    rw [← mul_sub, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans hx') hP.le
  have hls : |2 ^ p * Real.sin ((X : ℝ) / 2 ^ p) - 2 ^ p * Real.sin x| ≤ 2 ^ p * τ := by
    rw [← mul_sub, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans hx') hP.le
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add hc hlc), (abs_sub_le _ _ _).trans (add_le_add hs hls)⟩

/-- **Rounded rotation powers from a base close to a known angle.** Let `b = 2^(p+2)` be the
bias and `x ∈ [0, 3]` a real angle. Let the biased base `(U, V)` have `U > b`, `V ≥ b`, modulus
within `2^p` of `4^p`, `V - b ≤ 3 (U - b)`, and coordinates within `δ₀` of
`2^p (cos x, sin x)`. Then for every `k` with `20 k ≤ 2^p` the `k`-th rounded rotation power
is within `13 k + (9/4)(δ₀ + 5) k` of `2^p (cos (k x), sin (k x))`, and its biased coordinates
are below `2 b`. The base may come from any computation. -/
theorem rotationIterate_base_approx {p b U V : ℕ} {x δ₀ : ℝ} (hb : b = 2 ^ (p + 2))
    (hp : 20 ≤ 2 ^ p) (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hU : b < U) (hV : b ≤ V)
    (hnorm : (U - b) ^ 2 + (V - b) ^ 2 ≤ 4 ^ p + 2 ^ p ∧
      4 ^ p ≤ (U - b) ^ 2 + (V - b) ^ 2 + 2 ^ p)
    (hsmall : V - b ≤ 3 * (U - b))
    (hc0 : |(U : ℝ) - b - 2 ^ p * Real.cos x| ≤ δ₀)
    (hs0 : |(V : ℝ) - b - 2 ^ p * Real.sin x| ≤ δ₀) {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p b U V k).1 : ℝ) - b - 2 ^ p * Real.cos (k * x)| ≤
        13 * k + 9 / 4 * (δ₀ + 5) * k ∧
      |((rotationIterate p b U V k).2 : ℝ) - b - 2 ^ p * Real.sin (k * x)| ≤
        13 * k + 9 / 4 * (δ₀ + 5) * k ∧
      (rotationIterate p b U V k).1 < 2 * b ∧ (rotationIterate p b U V k).2 < 2 * b := by
  -- The hypotheses on the base, in real numbers.
  have hUr : ((U - b : ℕ) : ℝ) = (U : ℝ) - b := Nat.cast_sub hU.le
  have hVr : ((V - b : ℕ) : ℝ) = (V : ℝ) - b := Nat.cast_sub hV
  have hnormR : |((U : ℝ) - b) ^ 2 + ((V : ℝ) - b) ^ 2 - 4 ^ p| ≤ 2 ^ p := by
    have h1 : (((U - b) ^ 2 + (V - b) ^ 2 : ℕ) : ℝ) ≤ ((4 ^ p + 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast hnorm.1
    have h2 : ((4 ^ p : ℕ) : ℝ) ≤ (((U - b) ^ 2 + (V - b) ^ 2 + 2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast hnorm.2
    push_cast at h1 h2
    rw [hUr, hVr] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hsmallR : ((1 : ℕ) : ℝ) * ((V : ℝ) - b) ≤ 3 * ((U : ℝ) - b) := by
    rw [← hUr, ← hVr, Nat.cast_one, one_mul]
    exact_mod_cast hsmall
  -- The base and its first power are close to the point of its own angle.
  obtain ⟨hbU, hbV⟩ := abs_sub_cos_arctan_le (sub_pos.mpr (by exact_mod_cast hU))
    (sub_nonneg.mpr (by exact_mod_cast hV)) hnormR
  obtain ⟨h1c, h1s, -, -⟩ := rotationIterate_approx hb hbU hbV (k := 1) (by simpa using hp)
  simp only [Nat.cast_one, one_mul, mul_one] at h1c h1s
  have hc : |((rotationIterate p b U V 1).1 : ℝ) - b - 2 ^ p * Real.cos x| ≤ δ₀ + 5 := by
    have a1 := abs_le.mp h1c
    have a2 := abs_le.mp hbU
    have a3 := abs_le.mp hc0
    rw [abs_le]
    constructor <;> linarith
  have hs : |((rotationIterate p b U V 1).2 : ℝ) - b - 2 ^ p * Real.sin x| ≤ δ₀ + 5 := by
    have a1 := abs_le.mp h1s
    have a2 := abs_le.mp hbV
    have a3 := abs_le.mp hs0
    rw [abs_le]
    constructor <;> linarith
  have hfin := rotationIterate_fraction_approx (N := 1) (A := x) hb hU hV hnormR hsmallR
    one_pos (by simpa using hp) hx0 hx3 hc hs hk
  simp only [Nat.cast_one, div_one] at hfin
  exact hfin

/-- **Rounded rotation powers at an angle known within a tolerance, from the Taylor base.** Let
`X ≤ 2^p` and let `x ∈ [0, 3]` be within `τ` of `X/2^p`. Let the biased base `(U, V)` be the
Taylor sums of cosine and sine at `X/2^p`, at the scale `2^p`, plus `b`, with the conditions of
`rotationIterate_base_approx` on its modulus. Then the `k`-th rounded rotation power is within
`13 k + (9/4)(δ₀ + 5) k` of `2^p (cos (k x), sin (k x))`, with
`δ₀ = 2 (d + 1) + 2^p/(d + 1)! + 2^p τ`. The condition on the modulus holds when the sums are
within about half a unit of the circle. When it fails, take another fixed-point value `X`
within the tolerance of the angle, or any other base that passes, with
`rotationIterate_base_approx`. -/
theorem rotationIterate_taylor_approx {p b X d U V : ℕ} {x τ : ℝ} (hb : b = 2 ^ (p + 2))
    (hp : 20 ≤ 2 ^ p) (hX : X ≤ 2 ^ p) (hx : |x - (X : ℝ) / 2 ^ p| ≤ τ) (hx0 : 0 ≤ x)
    (hx3 : x ≤ 3) (hUc : (U : ℤ) = b + trigTaylorCos (2 ^ p) X d)
    (hVs : (V : ℤ) = b + trigTaylorSin (2 ^ p) X d) (hU : b < U) (hV : b ≤ V)
    (hnorm : (U - b) ^ 2 + (V - b) ^ 2 ≤ 4 ^ p + 2 ^ p ∧
      4 ^ p ≤ (U - b) ^ 2 + (V - b) ^ 2 + 2 ^ p)
    (hsmall : V - b ≤ 3 * (U - b)) {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p b U V k).1 : ℝ) - b - 2 ^ p * Real.cos (k * x)| ≤
        13 * k + 9 / 4 * (2 * (d + 1) + 2 ^ p / (d + 1).factorial + 2 ^ p * τ + 5) * k ∧
      |((rotationIterate p b U V k).2 : ℝ) - b - 2 ^ p * Real.sin (k * x)| ≤
        13 * k + 9 / 4 * (2 * (d + 1) + 2 ^ p / (d + 1).factorial + 2 ^ p * τ + 5) * k ∧
      (rotationIterate p b U V k).1 < 2 * b ∧ (rotationIterate p b U V k).2 < 2 * b := by
  obtain ⟨hc0, hs0⟩ := abs_trigTaylor_sub_le (d := d) hX hx
  have hUt : (U : ℝ) - b = (trigTaylorCos (2 ^ p) X d : ℝ) := by
    have h : (U : ℝ) = (b : ℝ) + (trigTaylorCos (2 ^ p) X d : ℝ) := by exact_mod_cast hUc
    rw [h]
    ring
  have hVt : (V : ℝ) - b = (trigTaylorSin (2 ^ p) X d : ℝ) := by
    have h : (V : ℝ) = (b : ℝ) + (trigTaylorSin (2 ^ p) X d : ℝ) := by exact_mod_cast hVs
    rw [h]
    ring
  rw [← hUt] at hc0
  rw [← hVt] at hs0
  exact rotationIterate_base_approx hb hp hx0 hx3 hU hV hnorm hsmall hc0 hs0 hk

/-! ### An enclosure of `(π/2) (a/q) tan β` -/

/-- **An enclosure of `(π/2) (a/q) tan β` from fixed-point data.** Let `C` and `S` be natural
numbers within `e` of `2^p cos β` and `2^p sin β`, with `e < C` and `e ≤ S`, and let
`piFixed p` be at least its own error bound `5 p + 41`. Then `(π/2) (a/q) tan β` lies between
`a (π̃ - E)(S - e) / (2 q 2^p (C + e))` and `a (π̃ + E)(S + e) / (2 q 2^p (C - e))`, with
`π̃ = piFixed p` and `E = 5 p + 41`. So if these two rational numbers are within `τ` of
`X/2^p`, two comparisons of rational numbers, then `(π/2) (a/q) tan β` is within `τ` of
`X/2^p`. This is the input of `rotationIterate_taylor_approx` for the angle
`x = (π/2) (a/q) tan β`. -/
theorem abs_halfPi_mul_tan_sub_le {p a q C S e X : ℕ} {β : ℝ} {τ : ℚ}
    (hcos : |(C : ℝ) - 2 ^ p * Real.cos β| ≤ e) (hsin : |(S : ℝ) - 2 ^ p * Real.sin β| ≤ e)
    (heC : e < C) (heS : e ≤ S) (hq : 0 < q) (hπ : 5 * (p : ℤ) + 41 ≤ piFixed p)
    (hlo : (X : ℚ) / 2 ^ p - τ ≤
      (a : ℚ) * ((piFixed p : ℚ) - (5 * p + 41)) * ((S : ℚ) - e) /
        (2 * q * 2 ^ p * ((C : ℚ) + e)))
    (hhi : (a : ℚ) * ((piFixed p : ℚ) + (5 * p + 41)) * ((S : ℚ) + e) /
        (2 * q * 2 ^ p * ((C : ℚ) - e)) ≤ (X : ℚ) / 2 ^ p + τ) :
    |Real.pi / 2 * (a / q) * Real.tan β - (X : ℝ) / 2 ^ p| ≤ τ := by
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have heCR : (e : ℝ) < C := by exact_mod_cast heC
  have heSR : (e : ℝ) ≤ S := by exact_mod_cast heS
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hπR : 5 * (p : ℝ) + 41 ≤ (piFixed p : ℝ) := by exact_mod_cast hπ
  obtain ⟨hc1, hc2⟩ := abs_le.mp hcos
  obtain ⟨hs1, hs2⟩ := abs_le.mp hsin
  obtain ⟨hp1, hp2⟩ := abs_le.mp (abs_piFixed_sub_le p)
  -- Names for the three exact quantities.
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 ^ p * Real.cos β := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = 2 ^ p * Real.sin β := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = 2 ^ p * Real.pi := ⟨_, rfl⟩
  rw [← hc₀] at hc1 hc2
  rw [← hs₀] at hs1 hs2
  rw [← hw₀] at hp1 hp2
  have hc₀pos : 0 < c₀ := by linarith
  have hs₀nn : 0 ≤ s₀ := by linarith
  have hw₀nn : 0 ≤ w₀ := by linarith
  have hcosβ : Real.cos β ≠ 0 := by
    intro h0
    rw [hc₀, h0, mul_zero] at hc₀pos
    exact lt_irrefl _ hc₀pos
  have hx : Real.pi / 2 * (a / q) * Real.tan β = a * w₀ * s₀ / (2 * q * 2 ^ p * c₀) := by
    rw [Real.tan_eq_sin_div_cos, hw₀, hs₀, hc₀]
    field
  -- The two rational bounds, in real numbers.
  have hloR : (X : ℝ) / 2 ^ p - τ ≤
      a * ((piFixed p : ℝ) - (5 * p + 41)) * ((S : ℝ) - e) /
        (2 * q * 2 ^ p * ((C : ℝ) + e)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hlo
    push_cast at h
    exact h
  have hhiR : a * ((piFixed p : ℝ) + (5 * p + 41)) * ((S : ℝ) + e) /
      (2 * q * 2 ^ p * ((C : ℝ) - e)) ≤ (X : ℝ) / 2 ^ p + τ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhi
    push_cast at h
    exact h
  have hfac : (0 : ℝ) < 2 * q * 2 ^ p := mul_pos (mul_pos two_pos hqR) hP
  have hπ1 : (piFixed p : ℝ) - (5 * p + 41) ≤ w₀ := by linarith
  have hπ2 : w₀ ≤ (piFixed p : ℝ) + (5 * p + 41) := by linarith
  have hπ3 : 0 ≤ (piFixed p : ℝ) + (5 * p + 41) := by linarith
  -- Monotonicity of the quotient in its three factors.
  have hlow : a * ((piFixed p : ℝ) - (5 * p + 41)) * ((S : ℝ) - e) /
      (2 * q * 2 ^ p * ((C : ℝ) + e)) ≤ a * w₀ * s₀ / (2 * q * 2 ^ p * c₀) := by
    refine div_le_div₀ (mul_nonneg (mul_nonneg haR hw₀nn) hs₀nn) ?_ (mul_pos hfac hc₀pos) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hπ1 haR) (by linarith) (by linarith)
        (mul_nonneg haR hw₀nn)
    · exact mul_le_mul_of_nonneg_left (by linarith) hfac.le
  have hupp : a * w₀ * s₀ / (2 * q * 2 ^ p * c₀) ≤
      a * ((piFixed p : ℝ) + (5 * p + 41)) * ((S : ℝ) + e) /
        (2 * q * 2 ^ p * ((C : ℝ) - e)) := by
    refine div_le_div₀ (mul_nonneg (mul_nonneg haR hπ3) (by linarith)) ?_
      (mul_pos hfac (by linarith)) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hπ2 haR) (by linarith) hs₀nn
        (mul_nonneg haR hπ3)
    · exact mul_le_mul_of_nonneg_left (by linarith) hfac.le
  rw [hx, abs_le]
  constructor <;> linarith

end CAS.Numerics
