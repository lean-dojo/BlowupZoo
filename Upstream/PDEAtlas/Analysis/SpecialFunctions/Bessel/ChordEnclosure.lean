/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.IntegralRepresentation
public import PDE.Analysis.Approximation.LinearInterpolation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The second derivative of `J_{l+1/2}` and the enclosure of its range on an interval

## Motivation

The value of `J_{l+1/2}` is computed at the two ends of an interval `[a, b]` with `0 < a < b`.
How far can the function be from the chord through these two values, anywhere on the interval?

## The idea

On `r > 0`, `J_{l+1/2}(r) = √r g(r)` with `g = √(2/π) j_l`, a smooth function on the line whose
derivatives of every order `k` are at most `√2/√(π(2k+1)(2l+1))`. Two derivatives of the
product give `J'' = -g/(4 r^{3/2}) + g'/r^{1/2} + r^{1/2} g''`, hence
`|J''_{l+1/2}(z)| ≤ √(2/((2l+1)π)) (1/(4 z^{3/2}) + 1/(√3 z^{1/2}) + z^{1/2}/√5)`. The first two
terms decrease and the third increases in `z`, so on `[a, b]` the bound is at most its first two
terms at `a` plus its third term at `b`. A function with `|f''| ≤ M` on `(a, b)` stays within
`M (b - a)²/8` of its chord.

## Main results

* `hasDerivAt_deriv_sqrt_mul` (all twice differentiable `g`, all `z > 0`): the second derivative
  of `r ↦ √r g(r)`.
* `iteratedDeriv_two_besselJ_add_half` (all `l`, all `z > 0`): the formula for `J''_{l+1/2}`.
* `abs_iteratedDeriv_two_besselJ_add_half_le` (all `l`, all `z > 0`): the bound of `J''_{l+1/2}`
  printed on p. 70 of arXiv:2509.25116v3.
* `abs_besselJ_add_half_sub_linearInterpolant_le` (all `l`, all `0 < a < b`, all `x ∈ [a, b]`):
  the chord enclosure of p. 70 with the explicit remainder.
* `besselJ_add_half_mem_Icc_of_endpoints` (the same): the hull of the endpoint values, enlarged
  by the remainder, contains the range on `[a, b]`.

## Relations

The derivative bounds of `g` are `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le` of
`IntegralRepresentation`, the factorization is `besselJ_add_half` of `Bessel.HalfInteger`, and
the chord estimate is `Approximation.abs_sub_linearInterpolant_le_uniform`.

## What stays open

The endpoint values themselves: the paper computes them with a ball arithmetic library, and a
kernel program for them is not part of this module.
-/

@[expose] public section

open Real Set
open scoped Topology

namespace PDE.Analysis.SpecialFunctions

open CAS.Analysis.SpecialFunctions

/-- **Two derivatives of `√r g(r)`.** For `z > 0`, a function `g` with derivative `g₁` on the
line and `g₁` with derivative `g₂` at `z`, the derivative of `r ↦ √r g(r)` has at `z` the
derivative `-g(z)/(4 z √z) + g₁(z)/√z + √z g₂`. -/
theorem hasDerivAt_deriv_sqrt_mul {g g₁ : ℝ → ℝ} {g₂ z : ℝ} (hz : 0 < z)
    (hg : ∀ r, HasDerivAt g (g₁ r) r) (hg₁ : HasDerivAt g₁ g₂ z) :
    HasDerivAt (deriv fun r ↦ √r * g r)
      (-(1 / (4 * (z * √z))) * g z + 1 / √z * g₁ z + √z * g₂) z := by
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hF : ∀ r, 0 < r → HasDerivAt (fun r ↦ √r * g r) (1 / (2 * √r) * g r + √r * g₁ r) r :=
    fun r hr ↦ (Real.hasDerivAt_sqrt hr.ne').mul (hg r)
  have hev : (deriv fun r ↦ √r * g r) =ᶠ[𝓝 z] fun r ↦ 1 / (2 * √r) * g r + √r * g₁ r := by
    filter_upwards [Ioi_mem_nhds hz] with r hr using (hF r hr).deriv
  have hs := Real.hasDerivAt_sqrt hz.ne'
  have hinv : HasDerivAt (fun r ↦ 1 / (2 * √r)) (-(1 / (4 * (z * √z)))) z := by
    have h := (hs.const_mul 2).fun_inv (by positivity : 2 * √z ≠ 0)
    rw [mul_pow, Real.sq_sqrt hz.le] at h
    convert h using 1
    · funext r
      rw [one_div]
    · field_simp
      norm_num
  have h := (hinv.mul (hg z)).add (hs.mul hg₁)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert h using 1
  field_simp
  ring

/-- **The second derivative of `J_{l+1/2}`.** For every `l` and every `z > 0`,
`J''_{l+1/2}(z) = -g(z)/(4 z √z) + g'(z)/√z + √z g''(z)` with the smooth function
`g = √(2/π) j_l`, because `J_{l+1/2}(r) = √r g(r)` on `r > 0`. -/
theorem iteratedDeriv_two_besselJ_add_half (l : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv 2 (fun r ↦ besselJ (l + 1 / 2) r) z =
      -(1 / (4 * (z * √z))) * (√(2 / π) * sphericalBesselJ l z) +
        1 / √z * iteratedDeriv 1 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z +
        √z * iteratedDeriv 2 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z := by
  set g : ℝ → ℝ := fun r ↦ √(2 / π) * sphericalBesselJ l r with hgdef
  have hsm : ContDiff ℝ 2 g := contDiff_const.mul (contDiff_sphericalBesselJ l)
  have hg : ∀ r, HasDerivAt g (iteratedDeriv 1 g r) r := fun r ↦ by
    rw [iteratedDeriv_one]
    exact ((hsm.differentiable (by norm_num)) r).hasDerivAt
  have hg₁ : HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g z) z := by
    rw [show iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) from iteratedDeriv_succ]
    exact ((hsm.differentiable_iteratedDeriv' 1) z).hasDerivAt
  have hEq := Set.EqOn.iteratedDeriv_of_isOpen (f := fun r ↦ besselJ (l + 1 / 2) r)
    (g := fun r ↦ √r * g r) (s := Ioi 0) (fun r hr ↦ by
      change besselJ (l + 1 / 2) r = √r * (√(2 / π) * sphericalBesselJ l r)
      rw [besselJ_add_half l (le_of_lt hr), show 2 * r / π = 2 / π * r by ring,
        Real.sqrt_mul (by positivity) r]
      ring) isOpen_Ioi 2 hz
  rw [hEq, show iteratedDeriv 2 (fun r ↦ √r * g r) = deriv (iteratedDeriv 1 fun r ↦ √r * g r)
    from iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_sqrt_mul hz hg hg₁).deriv

/-- **The bound of `J''_{l+1/2}`** (Hou, Wang and Yang, arXiv:2509.25116v3, p. 70). For every `l`
and every `z > 0`,
`|J''_{l+1/2}(z)| ≤ √(2/((2l+1)π)) (1/(4 z^{3/2}) + 1/(√3 z^{1/2}) + z^{1/2}/√5)`,
with `z^{3/2}` written `z √z`. The three terms are the bounds of `g`, `g'` and `g''` for
`g = √(2/π) j_l` in the formula `iteratedDeriv_two_besselJ_add_half`. -/
theorem abs_iteratedDeriv_two_besselJ_add_half_le (l : ℕ) {z : ℝ} (hz : 0 < z) :
    |iteratedDeriv 2 (fun r ↦ besselJ (l + 1 / 2) r) z| ≤
      √(2 / ((2 * l + 1) * π)) * (1 / (4 * (z * √z)) + 1 / (√3 * √z) + √z / √5) := by
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  set K : ℝ := √(2 / ((2 * l + 1) * π)) with hK
  -- The three derivative bounds, with the factor `1/√(2k+1)` taken out.
  have hB : ∀ k : ℕ, |iteratedDeriv k (fun r ↦ √(2 / π) * sphericalBesselJ l r) z| ≤
      K / √(2 * k + 1) := fun k ↦ by
    refine (abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le l k z).trans (le_of_eq ?_)
    rw [hK, show π * ((2 * (k : ℝ) + 1) * (2 * l + 1)) = (2 * k + 1) * ((2 * l + 1) * π) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two]
    field_simp
  have h0 : |√(2 / π) * sphericalBesselJ l z| ≤ K := by
    have h := hB 0
    rw [iteratedDeriv_zero, Nat.cast_zero, mul_zero, zero_add, Real.sqrt_one, div_one] at h
    exact h
  have h1 : |iteratedDeriv 1 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z| ≤ K / √3 := by
    have h := hB 1
    rw [Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num] at h
    exact h
  have h2 : |iteratedDeriv 2 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z| ≤ K / √5 := by
    have h := hB 2
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) + 1 = 5 by norm_num] at h
    exact h
  rw [iteratedDeriv_two_besselJ_add_half l hz]
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  calc |-(1 / (4 * (z * √z))) * (√(2 / π) * sphericalBesselJ l z) +
        1 / √z * iteratedDeriv 1 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z +
        √z * iteratedDeriv 2 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z|
      ≤ 1 / (4 * (z * √z)) * |√(2 / π) * sphericalBesselJ l z| +
        1 / √z * |iteratedDeriv 1 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z| +
        √z * |iteratedDeriv 2 (fun r ↦ √(2 / π) * sphericalBesselJ l r) z| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_of_nonneg hsz.le]
    _ ≤ 1 / (4 * (z * √z)) * K + 1 / √z * (K / √3) + √z * (K / √5) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by positivity))) (mul_le_mul_of_nonneg_left h2 hsz.le)
    _ = K * (1 / (4 * (z * √z)) + 1 / (√3 * √z) + √z / √5) := by
        field_simp

/-- **The chord enclosure of `J_{l+1/2}`** (Hou, Wang and Yang, arXiv:2509.25116v3, p. 70). For
`0 < a < b` and `x ∈ [a, b]`, the value `J_{l+1/2}(x)` is within
`√(2/((2l+1)π)) (1/(4 a √a) + 1/(√3 √a) + √b/√5) (b - a)²/8` of the affine interpolant of the two
endpoint values. So the hull of the endpoint values, enlarged by this remainder in both
directions, contains the range of `J_{l+1/2}` on `[a, b]`. -/
theorem abs_besselJ_add_half_sub_linearInterpolant_le (l : ℕ) {a b x : ℝ} (ha : 0 < a)
    (hab : a < b) (hx : x ∈ Icc a b) :
    |besselJ (l + 1 / 2) x - Approximation.linearInterpolant a b (besselJ (l + 1 / 2) a)
        (besselJ (l + 1 / 2) b) x| ≤
      √(2 / ((2 * l + 1) * π)) * (1 / (4 * (a * √a)) + 1 / (√3 * √a) + √b / √5) *
        (b - a) ^ 2 / 8 := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  set g : ℝ → ℝ := fun r ↦ √(2 / π) * sphericalBesselJ l r with hgdef
  have hsm : ContDiff ℝ 2 g := contDiff_const.mul (contDiff_sphericalBesselJ l)
  have hg : ∀ r, HasDerivAt g (iteratedDeriv 1 g r) r := fun r ↦ by
    rw [iteratedDeriv_one]
    exact ((hsm.differentiable (by norm_num)) r).hasDerivAt
  have hfg : ∀ r, 0 ≤ r → besselJ (l + 1 / 2) r = √r * g r := fun r hr ↦ by
    change besselJ (l + 1 / 2) r = √r * (√(2 / π) * sphericalBesselJ l r)
    rw [besselJ_add_half l hr, show 2 * r / π = 2 / π * r by ring,
      Real.sqrt_mul (by positivity) r]
    ring
  have hev : ∀ y, 0 < y → (fun r ↦ besselJ (l + 1 / 2) r) =ᶠ[𝓝 y] fun r ↦ √r * g r :=
    fun y hy ↦ by
      filter_upwards [Ioi_mem_nhds hy] with r hr using hfg r (le_of_lt hr)
  -- The first derivative on `r > 0`.
  have hd1 : ∀ y, 0 < y → HasDerivAt (fun r ↦ besselJ (l + 1 / 2) r)
      (deriv (fun r ↦ √r * g r) y) y := fun y hy ↦
    (((Real.hasDerivAt_sqrt hy.ne').mul (hg y)).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (hev y hy)
  -- The second derivative on `r > 0`, and its value.
  have hg₁ : ∀ y, HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g y) y := fun y ↦ by
    rw [show iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) from iteratedDeriv_succ]
    exact ((hsm.differentiable_iteratedDeriv' 1) y).hasDerivAt
  have hd2 : ∀ y, 0 < y → HasDerivAt (deriv fun r ↦ √r * g r)
      (iteratedDeriv 2 (fun r ↦ besselJ (l + 1 / 2) r) y) y := fun y hy ↦ by
    rw [iteratedDeriv_two_besselJ_add_half l hy]
    exact hasDerivAt_deriv_sqrt_mul hy hg (hg₁ y)
  have hcont : ContinuousOn (fun r ↦ besselJ (l + 1 / 2) r) (Icc a b) := fun y hy ↦
    (hd1 y (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  -- The bound of the second derivative on `(a, b)`.
  have hbound : ∀ y ∈ Ioo a b, |iteratedDeriv 2 (fun r ↦ besselJ (l + 1 / 2) r) y| ≤
      √(2 / ((2 * l + 1) * π)) * (1 / (4 * (a * √a)) + 1 / (√3 * √a) + √b / √5) := by
    intro y hy
    have hy0 : 0 < y := ha.trans hy.1
    have hsy : 0 < √y := Real.sqrt_pos.mpr hy0
    have hay : √a ≤ √y := Real.sqrt_le_sqrt hy.1.le
    have hyb : √y ≤ √b := Real.sqrt_le_sqrt hy.2.le
    refine (abs_iteratedDeriv_two_besselJ_add_half_le l hy0).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h1 : 1 / (4 * (y * √y)) ≤ 1 / (4 * (a * √a)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul hy.1.le hay hsa.le hy0.le) (by norm_num))
    have h2 : 1 / (√3 * √y) ≤ 1 / (√3 * √a) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hay (Real.sqrt_nonneg _))
    have h3 : √y / √5 ≤ √b / √5 := div_le_div_of_nonneg_right hyb (Real.sqrt_nonneg _)
    linarith
  have h := Approximation.abs_sub_linearInterpolant_le_uniform hab hcont
    (fun y hy ↦ hd1 y (ha.trans hy.1)) (fun y hy ↦ hd2 y (ha.trans hy.1)) hbound hx
  exact h

/-- **The range of `J_{l+1/2}` on an interval** (Hou, Wang and Yang, arXiv:2509.25116v3, p. 70:
"the hull of the two interval endpoint values, enlarged by this remainder in both directions,
encloses the entire range"). For `0 < a < b`, if both endpoint values lie in `[lo, hi]`, then
`J_{l+1/2}(x) ∈ [lo - E, hi + E]` for every `x ∈ [a, b]`, with
`E = √(2/((2l+1)π)) (1/(4 a √a) + 1/(√3 √a) + √b/√5) (b - a)²/8`. -/
theorem besselJ_add_half_mem_Icc_of_endpoints (l : ℕ) {a b x lo hi : ℝ} (ha : 0 < a)
    (hab : a < b) (hx : x ∈ Icc a b) (hloa : lo ≤ besselJ (l + 1 / 2) a)
    (hlob : lo ≤ besselJ (l + 1 / 2) b) (hhia : besselJ (l + 1 / 2) a ≤ hi)
    (hhib : besselJ (l + 1 / 2) b ≤ hi) :
    besselJ (l + 1 / 2) x ∈
      Icc (lo - √(2 / ((2 * l + 1) * π)) * (1 / (4 * (a * √a)) + 1 / (√3 * √a) + √b / √5) *
          (b - a) ^ 2 / 8)
        (hi + √(2 / ((2 * l + 1) * π)) * (1 / (4 * (a * √a)) + 1 / (√3 * √a) + √b / √5) *
          (b - a) ^ 2 / 8) := by
  have h := abs_le.mp (abs_besselJ_add_half_sub_linearInterpolant_le l ha hab hx)
  have hup := Approximation.linearInterpolant_le hab hx hhia hhib
  have hlow : lo ≤ Approximation.linearInterpolant a b (besselJ (l + 1 / 2) a)
      (besselJ (l + 1 / 2) b) x := by
    have hneg := Approximation.linearInterpolant_le (B := -lo) hab hx (neg_le_neg hloa)
      (neg_le_neg hlob)
    have hid : Approximation.linearInterpolant a b (-besselJ (l + 1 / 2) a)
        (-besselJ (l + 1 / 2) b) x =
        -Approximation.linearInterpolant a b (besselJ (l + 1 / 2) a)
          (besselJ (l + 1 / 2) b) x := by
      unfold Approximation.linearInterpolant
      ring
    rw [hid] at hneg
    linarith
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end PDE.Analysis.SpecialFunctions
