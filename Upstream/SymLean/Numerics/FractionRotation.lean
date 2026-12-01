/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.ArctanRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cosines and sines of multiples of a fraction of an angle

## Motivation

A grid that is uniform in `β` on `[0, A]` has the nodes `k A / N`. When `A` is not a rational
multiple of `π`, for example `A = arctan (16/11)`, neither `trigPi` nor the arctangent base of
`ArctanRotation` reaches the angle `A / N`. How do we get `cos (k A / N)` and `sin (k A / N)` for
all `k`, in integers, with a proved error?

## The idea

Take any pair of integers `(u, v)` close to `2^p (cos (A/N), sin (A/N))`. It has an angle
`φ = arctan (v/u)` of its own, and if `u² + v²` is within `2^p` of `4^p` the pair is within one
unit of `2^p (cos φ, sin φ)`. So the rounded rotation powers follow `k φ` within `4 k` units.
Now run `N` steps and compare with `cos A` and `sin A`, which are known: if the `N`-th power is
within `δ` units of them, then `N φ` and `A` have cosines and sines within `(4N + δ)/2^p`, and
since both angles lie in `[0, 3]` they differ by at most `9/4` of that. Hence `φ` is `A/N` up
to `(9/4)(4N + δ)/(N 2^p)`, and the `k`-th power is within `13 k + (9/4) δ k/N` units of
`2^p (cos (k A/N), sin (k A/N))`. The base is not certified by a formula. It is certified by
where its `N`-th power lands.

## Main results

* `abs_sub_le_of_abs_cos_sub_cos_le` (all real `x`, `y` with `|x - y| ≤ 3`): cosines and sines
  within `η` give `|x - y| ≤ (9/4) η`.
* `abs_sub_cos_arctan_le` (all `u > 0`, `v ≥ 0` with `|u² + v² - 4^p| ≤ 2^p`): the pair is
  within `1` of `2^p (cos φ, sin φ)`, `φ = arctan (v/u)`.
* `rotationIterate_fraction_approx` (all bases with these two properties, all `N`, all angles
  `A` in `[0, 3]`, all `k` with `20 k ≤ 2^p`): the bound `13 k + (9/4) δ k/N` above.
* `rotationIterate_arctan_fraction_approx` (the same, for `A = arctan (a/c)`): the end check is
  a comparison of natural numbers with `arctanTrig`.
* `rotationRows_arctan_fraction_approx` (the same): the kernel form. Every hypothesis is a
  comparison of natural numbers and the `N`-th power is read from the packed rows.

## Relations

Uses `rotationIterate_approx` of `RotationIteration` twice, at `N` and at `k`, and
`abs_arctanTrig_sub_le` of `ArctanRotation` for the known end values. Mathlib gives
`Real.mul_le_sin` (Jordan's inequality) and the Lipschitz bounds of cosine and sine.

With `N = 1` the theorem covers a base that is only known to be within `δ` of
`2^p (cos x, sin x)` for an angle `x ∈ [0, 3]`, for example from the Taylor sums `trigTaylorCos`
and `trigTaylorSin` of `TrigFixedPoint` at an enclosure of `x`: the powers are then within
`13 k + (9/4) δ k` of `2^p (cos (k x), sin (k x))`. `rotationIterate_approx` needs `δ ≤ 1`.

## What stays open

The packed rows of these values are `rotationRows` with the same base, as in `ArctanRotation`.
-/

@[expose] public section

namespace CAS.Numerics

/-- If the cosines and the sines of `x` and `y` differ by at most `η` and `|x - y| ≤ 3`, then
`|x - y| ≤ (9/4) η`. The chord `2 |sin ((x - y)/2)|` is at most `√2 η`, and Jordan's inequality
turns the chord into the angle. -/
theorem abs_sub_le_of_abs_cos_sub_cos_le {x y η : ℝ} (hc : |Real.cos x - Real.cos y| ≤ η)
    (hs : |Real.sin x - Real.sin y| ≤ η) (hxy : |x - y| ≤ 3) : |x - y| ≤ 9 / 4 * η := by
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hπ3 := Real.pi_gt_three
  have hπ0 : 0 < Real.pi := Real.pi_pos
  -- The squared chord.
  have h1 : (Real.cos x - Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 =
      4 * Real.sin ((x - y) / 2) ^ 2 := by
    have hcos : Real.cos (x - y) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((x - y) / 2)
      rw [show 2 * ((x - y) / 2) = x - y by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]
    rw [Real.cos_sub] at hcos
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  have h2 : 4 * Real.sin ((x - y) / 2) ^ 2 ≤ 2 * η ^ 2 := by
    rw [← h1]
    nlinarith [sq_abs (Real.cos x - Real.cos y), sq_abs (Real.sin x - Real.sin y),
      abs_nonneg (Real.cos x - Real.cos y), abs_nonneg (Real.sin x - Real.sin y)]
  -- Jordan's inequality at `t = |x - y| / 2`.
  set t : ℝ := |x - y| / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h3 : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht0 (by rw [ht]; linarith)
  have h4 : Real.sin t ^ 2 = Real.sin ((x - y) / 2) ^ 2 := by
    rw [ht]
    rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, show -(x - y) / 2 = -((x - y) / 2) by ring, Real.sin_neg, neg_sq]
  have h5 : (2 / Real.pi * t) ^ 2 ≤ η ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / Real.pi * t) h3 2
    rw [h4] at h
    linarith
  rw [show |x - y| = 2 * t by rw [ht]; ring]
  by_contra hcon
  push Not at hcon
  have hη : 0 ≤ η := (abs_nonneg _).trans hc
  have h6 : (2 / Real.pi * (9 / 8 * η)) ^ 2 < (2 / Real.pi * t) ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (by positivity)
      two_ne_zero
  have h7 : η ^ 2 / 2 ≤ (2 / Real.pi * (9 / 8 * η)) ^ 2 := by
    have e : (2 / Real.pi * (9 / 8 * η)) ^ 2 = 81 / 16 * η ^ 2 / Real.pi ^ 2 := by
      field_simp
      ring
    have hπ2 : Real.pi ^ 2 ≤ 10 := by nlinarith
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hπ2 (sq_nonneg η)]
  linarith

/-- A pair `(u, v)` with `u > 0`, `v ≥ 0` and `|u² + v² - 4^p| ≤ 2^p` is within `1` of
`2^p (cos φ, sin φ)` in each coordinate, where `φ = arctan (v/u)` is its own angle. -/
theorem abs_sub_cos_arctan_le {p : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (huv : |u ^ 2 + v ^ 2 - 4 ^ p| ≤ 2 ^ p) :
    |u - 2 ^ p * Real.cos (Real.arctan (v / u))| ≤ 1 ∧
      |v - 2 ^ p * Real.sin (Real.arctan (v / u))| ≤ 1 := by
  set S : ℝ := u ^ 2 + v ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set s : ℝ := √S with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hS0
  have hss : s ^ 2 = S := Real.sq_sqrt hS0.le
  have hus : u ≤ s := Real.le_sqrt_of_sq_le (by rw [hS]; nlinarith [sq_nonneg v])
  have hvs : v ≤ s := Real.le_sqrt_of_sq_le (by rw [hS]; nlinarith [sq_nonneg u])
  have hroot : √(1 + (v / u) ^ 2) = s / u := by
    rw [show 1 + (v / u) ^ 2 = S / u ^ 2 by rw [hS]; field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hu.le]
  have hcos : Real.cos (Real.arctan (v / u)) = u / s := by
    rw [Real.cos_arctan, hroot, one_div, inv_div]
  have hsin : Real.sin (Real.arctan (v / u)) = v / s := by
    rw [Real.sin_arctan, hroot]
    field_simp
  set P : ℝ := 2 ^ p with hP
  have hP0 : 0 < P := by positivity
  have h4 : (4 : ℝ) ^ p = P ^ 2 := by
    rw [hP, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4] at huv
  -- The modulus is within `1` of `2^p`.
  have hsP : |s - P| ≤ 1 := by
    have h := abs_le.mp huv
    have hprod : (s - P) * (s + P) = S - P ^ 2 := by rw [← hss]; ring
    rw [abs_le]
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      nlinarith
  rw [hcos, hsin]
  have e1 : u - P * (u / s) = u / s * (s - P) := by field_simp
  have e2 : v - P * (v / s) = v / s * (s - P) := by field_simp
  have hu1 : |u / s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hs0).mpr hus
  have hv1 : |v / s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hs0).mpr hvs
  constructor
  · rw [e1, abs_mul]
    exact (mul_le_mul hu1 hsP (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  · rw [e2, abs_mul]
    exact (mul_le_mul hv1 hsP (abs_nonneg _) zero_le_one).trans (one_mul 1).le

/-- **Rounded rotation powers at a fraction of an angle.** Let `b = 2^(p+2)` be the bias and
`(U, V)` a biased base with `u = U - b > 0`, `v = V - b ≥ 0`, `|u² + v² - 4^p| ≤ 2^p` and
`N v ≤ 3 u`. Let `A ∈ [0, 3]`. If the `N`-th rounded rotation power is within `δ` of
`2^p (cos A, sin A)` in each coordinate, then for every `k` with `20 k ≤ 2^p` the `k`-th power is
within `13 k + (9/4) δ k/N` of `2^p (cos (k A/N), sin (k A/N))`, and its biased coordinates are
below `2 b`. So one run of `N` steps certifies the base for the angle `A/N`. -/
theorem rotationIterate_fraction_approx {p b U V N : ℕ} {A δ : ℝ} (hb : b = 2 ^ (p + 2))
    (hU : b < U) (hV : b ≤ V)
    (hnorm : |((U : ℝ) - b) ^ 2 + ((V : ℝ) - b) ^ 2 - 4 ^ p| ≤ 2 ^ p)
    (hsmall : (N : ℝ) * ((V : ℝ) - b) ≤ 3 * ((U : ℝ) - b)) (hN0 : 0 < N)
    (hN : 20 * N ≤ 2 ^ p) (hA0 : 0 ≤ A) (hA : A ≤ 3)
    (hc : |((rotationIterate p b U V N).1 : ℝ) - b - 2 ^ p * Real.cos A| ≤ δ)
    (hs : |((rotationIterate p b U V N).2 : ℝ) - b - 2 ^ p * Real.sin A| ≤ δ)
    {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p b U V k).1 : ℝ) - b - 2 ^ p * Real.cos (k * (A / N))| ≤
        13 * k + 9 / 4 * δ * (k / N) ∧
      |((rotationIterate p b U V k).2 : ℝ) - b - 2 ^ p * Real.sin (k * (A / N))| ≤
        13 * k + 9 / 4 * δ * (k / N) ∧
      (rotationIterate p b U V k).1 < 2 * b ∧ (rotationIterate p b U V k).2 < 2 * b := by
  set u : ℝ := (U : ℝ) - b with hu
  set v : ℝ := (V : ℝ) - b with hv
  have hu0 : 0 < u := sub_pos.mpr (by exact_mod_cast hU)
  have hv0 : 0 ≤ v := sub_nonneg.mpr (by exact_mod_cast hV)
  set φ : ℝ := Real.arctan (v / u) with hφ
  obtain ⟨hbU, hbV⟩ := abs_sub_cos_arctan_le hu0 hv0 hnorm
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP0 : (0 : ℝ) < 2 ^ p := by positivity
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hc
  -- The angle of the base is small: `0 ≤ N φ ≤ 3`.
  have hφ0 : 0 ≤ φ := Real.arctan_nonneg.mpr (by positivity)
  have hNφ : N * φ ≤ 3 := by
    calc (N : ℝ) * φ ≤ N * (v / u) :=
          mul_le_mul_of_nonneg_left (Real.arctan_le_self (by positivity)) hNr.le
      _ = N * v / u := by ring
      _ ≤ 3 := by rw [div_le_iff₀ hu0]; exact hsmall
  -- After `N` steps the powers are at `N φ` and at `A`.
  obtain ⟨hcN, hsN, -, -⟩ := rotationIterate_approx hb hbU hbV (k := N) hN
  set η : ℝ := (4 * N + δ) / 2 ^ p with hη
  have hcη : |Real.cos (N * φ) - Real.cos A| ≤ η := by
    have h : |2 ^ p * Real.cos (N * φ) - 2 ^ p * Real.cos A| ≤ 4 * N + δ := by
      calc |(2 : ℝ) ^ p * Real.cos (N * φ) - 2 ^ p * Real.cos A|
          = |(((rotationIterate p b U V N).1 : ℝ) - b - 2 ^ p * Real.cos A) -
              (((rotationIterate p b U V N).1 : ℝ) - b - 2 ^ p * Real.cos (N * φ))| := by
            congr 1
            ring
        _ ≤ δ + 4 * N := (abs_sub _ _).trans (add_le_add hc hcN)
        _ = 4 * N + δ := by ring
    rw [← mul_sub, abs_mul, abs_of_pos hP0] at h
    rw [hη, le_div_iff₀ hP0, mul_comm]
    exact h
  have hsη : |Real.sin (N * φ) - Real.sin A| ≤ η := by
    have h : |2 ^ p * Real.sin (N * φ) - 2 ^ p * Real.sin A| ≤ 4 * N + δ := by
      calc |(2 : ℝ) ^ p * Real.sin (N * φ) - 2 ^ p * Real.sin A|
          = |(((rotationIterate p b U V N).2 : ℝ) - b - 2 ^ p * Real.sin A) -
              (((rotationIterate p b U V N).2 : ℝ) - b - 2 ^ p * Real.sin (N * φ))| := by
            congr 1
            ring
        _ ≤ δ + 4 * N := (abs_sub _ _).trans (add_le_add hs hsN)
        _ = 4 * N + δ := by ring
    rw [← mul_sub, abs_mul, abs_of_pos hP0] at h
    rw [hη, le_div_iff₀ hP0, mul_comm]
    exact h
  have hclose : |N * φ - A| ≤ 9 / 4 * η := by
    refine abs_sub_le_of_abs_cos_sub_cos_le hcη hsη ?_
    have h0 : 0 ≤ (N : ℝ) * φ := mul_nonneg hNr.le hφ0
    rw [abs_le]
    constructor <;> linarith
  -- The `k`-th power is at `k φ`, and `k φ` is close to `k A / N`.
  obtain ⟨hck, hsk, hlt1, hlt2⟩ := rotationIterate_approx hb hbU hbV (k := k) hk
  have hang : |(k : ℝ) * φ - k * (A / N)| ≤ k / N * (9 / 4 * η) := by
    have e : (k : ℝ) * φ - k * (A / N) = k / N * (N * φ - A) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hclose (by positivity)
  have hscale : 2 ^ p * (k / N * (9 / 4 * η)) = 9 * k + 9 / 4 * δ * (k / N) := by
    rw [hη]
    field_simp
  refine ⟨?_, ?_, hlt1, hlt2⟩
  · calc |((rotationIterate p b U V k).1 : ℝ) - b - 2 ^ p * Real.cos (k * (A / N))|
        = |(((rotationIterate p b U V k).1 : ℝ) - b - 2 ^ p * Real.cos (k * φ)) +
            2 ^ p * (Real.cos (k * φ) - Real.cos (k * (A / N)))| := by
          congr 1
          ring
      _ ≤ 4 * k + 2 ^ p * (k / N * (9 / 4 * η)) := by
          refine (abs_add_le _ _).trans (add_le_add hck ?_)
          rw [abs_mul, abs_of_pos hP0]
          exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans hang) hP0.le
      _ = 13 * k + 9 / 4 * δ * (k / N) := by rw [hscale]; ring
  · calc |((rotationIterate p b U V k).2 : ℝ) - b - 2 ^ p * Real.sin (k * (A / N))|
        = |(((rotationIterate p b U V k).2 : ℝ) - b - 2 ^ p * Real.sin (k * φ)) +
            2 ^ p * (Real.sin (k * φ) - Real.sin (k * (A / N)))| := by
          congr 1
          ring
      _ ≤ 4 * k + 2 ^ p * (k / N * (9 / 4 * η)) := by
          refine (abs_add_le _ _).trans (add_le_add hsk ?_)
          rw [abs_mul, abs_of_pos hP0]
          exact mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans hang) hP0.le
      _ = 13 * k + 9 / 4 * δ * (k / N) := by rw [hscale]; ring

/-- **Rounded rotation powers at a fraction of the arctangent of a fraction.** The end values are
those of `arctanTrig p a c r`, with `r` the floor of `2^(p+2) √(a² + c²)`. If the `N`-th power of
the base `(U, V)` is within `d` of them, a comparison of natural numbers, then for every `k` with
`20 k ≤ 2^p` the `k`-th power is within `13 k + (9/4) (d + 1) k/N` of
`2^p (cos (k arctan (a/c) / N), sin (k arctan (a/c) / N))`. -/
theorem rotationIterate_arctan_fraction_approx {p b U V N a c r d : ℕ} (hb : b = 2 ^ (p + 2))
    (hU : b < U) (hV : b ≤ V)
    (hnorm : |((U : ℝ) - b) ^ 2 + ((V : ℝ) - b) ^ 2 - 4 ^ p| ≤ 2 ^ p)
    (hsmall : (N : ℝ) * ((V : ℝ) - b) ≤ 3 * ((U : ℝ) - b)) (hN0 : 0 < N)
    (hN : 20 * N ≤ 2 ^ p) (hc0 : 0 < c) (hr : r ^ 2 ≤ 4 ^ (p + 2) * (a ^ 2 + c ^ 2))
    (hr' : 4 ^ (p + 2) * (a ^ 2 + c ^ 2) < (r + 1) ^ 2)
    (hc : (rotationIterate p b U V N).1 ≤ (arctanTrig p a c r).1 + b + d ∧
      (arctanTrig p a c r).1 + b ≤ (rotationIterate p b U V N).1 + d)
    (hs : (rotationIterate p b U V N).2 ≤ (arctanTrig p a c r).2 + b + d ∧
      (arctanTrig p a c r).2 + b ≤ (rotationIterate p b U V N).2 + d)
    {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p b U V k).1 : ℝ) - b -
        2 ^ p * Real.cos (k * (Real.arctan (a / c) / N))| ≤ 13 * k + 9 / 4 * (d + 1) * (k / N) ∧
      |((rotationIterate p b U V k).2 : ℝ) - b -
        2 ^ p * Real.sin (k * (Real.arctan (a / c) / N))| ≤ 13 * k + 9 / 4 * (d + 1) * (k / N) ∧
      (rotationIterate p b U V k).1 < 2 * b ∧ (rotationIterate p b U V k).2 < 2 * b := by
  obtain ⟨hC, hS⟩ := abs_arctanTrig_sub_le hc0 hr hr'
  have hA0 : 0 ≤ Real.arctan ((a : ℝ) / c) := Real.arctan_nonneg.mpr (by positivity)
  have hA : Real.arctan ((a : ℝ) / c) ≤ 3 := by
    have h1 := Real.arctan_lt_pi_div_two ((a : ℝ) / c)
    have h2 : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hc1 : ((rotationIterate p b U V N).1 : ℝ) ≤ (arctanTrig p a c r).1 + b + d := by
    exact_mod_cast hc.1
  have hc2 : ((arctanTrig p a c r).1 : ℝ) + b ≤ (rotationIterate p b U V N).1 + d := by
    exact_mod_cast hc.2
  have hs1 : ((rotationIterate p b U V N).2 : ℝ) ≤ (arctanTrig p a c r).2 + b + d := by
    exact_mod_cast hs.1
  have hs2 : ((arctanTrig p a c r).2 : ℝ) + b ≤ (rotationIterate p b U V N).2 + d := by
    exact_mod_cast hs.2
  refine rotationIterate_fraction_approx (δ := d + 1) hb hU hV hnorm hsmall hN0 hN hA0 hA ?_ ?_ hk
  · have h := abs_le.mp hC
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  · have h := abs_le.mp hS
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

/-- **The kernel form.** All hypotheses are comparisons of natural numbers: the base `(U, V)` has
modulus within `2^p` of `4^p` and a small angle, `r` is the floor of `2^(p+2) √(a² + c²)`, and
slot `N` of the packed rows of `N + 1` rounded rotation powers is within `d` of
`arctanTrig p a c r`. Then every power `k` with `20 k ≤ 2^p` is within
`13 k + (9/4) (d + 1) k/N` of `2^p (cos (k arctan (a/c) / N), sin (k arctan (a/c) / N))`. -/
theorem rotationRows_arctan_fraction_approx {p b U V N a c r d w : ℕ} (hb : b = 2 ^ (p + 2))
    (hU : b < U) (hV : b ≤ V)
    (hnorm : (U - b) ^ 2 + (V - b) ^ 2 ≤ 4 ^ p + 2 ^ p ∧
      4 ^ p ≤ (U - b) ^ 2 + (V - b) ^ 2 + 2 ^ p)
    (hsmall : N * (V - b) ≤ 3 * (U - b)) (hN0 : 0 < N) (hN : 20 * N ≤ 2 ^ p) (hc0 : 0 < c)
    (hr : r ^ 2 ≤ 4 ^ (p + 2) * (a ^ 2 + c ^ 2))
    (hr' : 4 ^ (p + 2) * (a ^ 2 + c ^ 2) < (r + 1) ^ 2) (hw : 2 * b ≤ 2 ^ w)
    (hc : slot w N (rotationRowsStrict p b U V w (N + 1)).1 ≤ (arctanTrig p a c r).1 + b + d ∧
      (arctanTrig p a c r).1 + b ≤ slot w N (rotationRowsStrict p b U V w (N + 1)).1 + d)
    (hs : slot w N (rotationRowsStrict p b U V w (N + 1)).2 ≤ (arctanTrig p a c r).2 + b + d ∧
      (arctanTrig p a c r).2 + b ≤ slot w N (rotationRowsStrict p b U V w (N + 1)).2 + d)
    {k : ℕ} (hk : 20 * k ≤ 2 ^ p) :
    |((rotationIterate p b U V k).1 : ℝ) - b -
        2 ^ p * Real.cos (k * (Real.arctan (a / c) / N))| ≤ 13 * k + 9 / 4 * (d + 1) * (k / N) ∧
      |((rotationIterate p b U V k).2 : ℝ) - b -
        2 ^ p * Real.sin (k * (Real.arctan (a / c) / N))| ≤ 13 * k + 9 / 4 * (d + 1) * (k / N) ∧
      (rotationIterate p b U V k).1 < 2 * b ∧ (rotationIterate p b U V k).2 < 2 * b := by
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
  have hsmallR : (N : ℝ) * ((V : ℝ) - b) ≤ 3 * ((U : ℝ) - b) := by
    rw [← hUr, ← hVr]
    exact_mod_cast hsmall
  -- The powers fit the slots, so the slot read is the `N`-th power.
  obtain ⟨hbU, hbV⟩ := abs_sub_cos_arctan_le (sub_pos.mpr (by exact_mod_cast hU))
    (sub_nonneg.mpr (by exact_mod_cast hV)) hnormR
  have hfit : ∀ j < N + 1, (rotationIterate p b U V j).1 < 2 ^ w ∧
      (rotationIterate p b U V j).2 < 2 ^ w := by
    intro j hj
    obtain ⟨-, -, h1, h2⟩ := rotationIterate_approx hb hbU hbV (k := j) (by omega)
    exact ⟨h1.trans_le hw, h2.trans_le hw⟩
  rw [rotationRowsStrict_eq, slot_rotationRows_fst hfit (Nat.lt_succ_self N)] at hc
  rw [rotationRowsStrict_eq, slot_rotationRows_snd hfit (Nat.lt_succ_self N)] at hs
  exact rotationIterate_arctan_fraction_approx hb hU hV hnormR hsmallR hN0 hN hc0 hr hr' hc hs hk

end CAS.Numerics
