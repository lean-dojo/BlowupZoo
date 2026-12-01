/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Bessel.Basic
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Bessel functions of half-integer order

## Motivation

The ball modes of Lemma 4 of Hou, Wang and Yang are written with `J_{l+1/2}`, and LeanPDE proves
what it knows about them for the spherical Bessel functions `j_l`. Are these the same functions,
so that every fact about `j_l` is a fact about `J_{l+1/2}`?

## The idea

Yes: `J_{l+1/2}(x) = √(2x/π) j_l(x)` for `x ≥ 0`. Both sides are power series in `x`, and the
terms agree one by one, since `Γ(n + 3/2) = (2n + 1)‼ √π / 2^(n+1)` turns the Gamma factor of the
Bessel series into the double factorial of the series of `j_l`. For `x > 0` the factor
`√(2x/π)` is positive, so `J_{l+1/2}` and `j_l` have the same zeros and the same signs. The
results of LeanPDE on the zeros of `j_l` then give: `J_{l+1/2}` is positive on
`(0, √(l(l+1))]`, two consecutive orders have no common positive zero, and every positive zero
is simple.

## Main results

All of them hold for every natural number `l` (scope: all).

* `besselJ_add_half`: `J_{l+1/2}(x) = √(2x/π) j_l(x)` for `x ≥ 0`, with the versions
  `besselJ_add_three_halves` and `besselJ_natCast_sub_half` for the orders `l + 3/2` and
  `l - 1/2` as the paper writes them.
* `besselJ_half`: `J_{1/2}(x) = √(2x/π) sin x / x`, the case `l = 0`, a check of the conventions.
* `besselJ_add_half_eq_zero_iff`, `besselJ_add_half_pos_iff`: same zeros and same sign as `j_l`.
* `besselJ_add_half_pos_of_sq_le`: `J_{l+1/2} > 0` on `(0, √(l(l+1))]`.
* `besselJ_add_three_halves_ne_zero_of_eq_zero`: `J_{l+1/2}` and `J_{l+3/2}` have no common
  positive zero.
* `deriv_besselJ_add_half_ne_zero_of_eq_zero`: the positive zeros of `J_{l+1/2}` are simple.

## Relations

`besselJ_add_half` identifies `Real.besselJ` of the module `Basic` of this folder (the real part
of Mathlib's `Complex.besselJ`) with LeanPDE's `sphericalBesselJ`. The statements about zeros are
those of `sphericalBesselJ_pos_of_sq_le` and `sphericalBesselJ_succ_ne_zero_of_eq_zero`, moved
through this identity; the simplicity of the zeros uses `Real.hasDerivAt_besselJ`. The
derivative, the recurrence and Bessel's equation for `J_{l+1/2}` need no separate statement:
they are the cases
`ν = l + 1/2` of `Real.hasDerivAt_besselJ`, `Real.two_mul_self_mul_besselJ` and
`Real.besselJ_ode`. The modules of `NavierStokes/Nonuniqueness/Exact/Ball/` state Lemmas 4 and 5
of the paper with `J_{l+1/2}` through these results.

## What stays open

Nothing here is specific to the ball. Orders `ν` that are not half-integers have no such closed
link, and their zeros are not treated.

## References

* NIST Digital Library of Mathematical Functions, §10.47(ii), (10.47.3),
  <https://dlmf.nist.gov/10.47>.
* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): `j_n(z) = √(π/(2z)) J_{n+1/2}(z)`,
  p. 69.
-/

@[expose] public noncomputable section

open Real
open scoped Nat

namespace PDE.Analysis.SpecialFunctions

/-- **Half-integer order.** `J_{l+1/2}(x) = √(2x/π) j_l(x)` for `x ≥ 0` and every `l`, with
Mathlib's Bessel function on the left and LeanPDE's spherical Bessel function on the right. The
two power series agree term by term, by `Γ(n + 3/2) = (2n + 1)‼ √π / 2^(n+1)`. -/
theorem besselJ_add_half (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselJ (l + 1 / 2) x = √(2 * x / π) * sphericalBesselJ l x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  have hy : 0 ≤ y := by linarith
  set s := √y with hs
  set p := √π with hp
  have hs2 : s ^ 2 = y := Real.sq_sqrt hy
  have hp2 : p ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hp0 : 0 < p := Real.sqrt_pos.mpr pi_pos
  have hsqrt : √(2 * (2 * y) / π) = 2 * s / p := by
    rw [show 2 * (2 * y) / π = (2 * s / p) ^ 2 by rw [div_pow, mul_pow, hs2, hp2]; ring,
      Real.sqrt_sq (by positivity)]
  have hpow : y ^ ((l : ℝ) + 1 / 2) = y ^ l * s := by
    rw [Real.rpow_add' hy (by positivity), Real.rpow_natCast, hs, Real.sqrt_eq_rpow]
  refine (hasSum_besselJ ((l : ℝ) + 1 / 2) hx).unique ?_
  convert (summable_sphericalBesselTerm l (2 * y)).hasSum.mul_left
    (√(2 * (2 * y) / π) * (2 * y) ^ l) using 1
  · funext k
    have hd : ((2 * l + 2 * k + 1)‼ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [show 2 * y / 2 = y by ring,
      show (l : ℝ) + 1 / 2 + k + 1 = ((l + k : ℕ) : ℝ) + 1 + 1 / 2 by push_cast; ring,
      Real.Gamma_nat_add_one_add_half, ← hp, hpow, hsqrt, sphericalBesselTerm,
      show 2 * (l + k) + 1 = 2 * l + 2 * k + 1 by ring, neg_div,
      neg_pow ((2 * y) ^ 2 / 2)]
    generalize (-1 : ℝ) ^ k = σ
    field_simp
    ring
  · rw [sphericalBesselJ_eq_pow_mul, reducedSphericalBesselJ, mul_assoc]

/-- `J_{l+3/2}(x) = √(2x/π) j_{l+1}(x)` for `x ≥ 0`, the order written as the paper does. -/
theorem besselJ_add_three_halves (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselJ (l + 3 / 2) x = √(2 * x / π) * sphericalBesselJ (l + 1) x := by
  rw [← besselJ_add_half (l + 1) hx]
  congr 1
  push_cast
  ring

/-- `J_{l-1/2}(x) = √(2x/π) j_{l-1}(x)` for `l ≥ 1` and `x ≥ 0`, the order written as the paper
does. -/
theorem besselJ_natCast_sub_half {l : ℕ} (hl : 1 ≤ l) {x : ℝ} (hx : 0 ≤ x) :
    besselJ (l - 1 / 2) x = √(2 * x / π) * sphericalBesselJ (l - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Nat.add_sub_cancel, ← besselJ_add_half m hx]
  congr 1
  push_cast
  ring

/-- `J_{1/2}(x) = √(2x/π) sin x / x` for `x > 0`: the case `l = 0`, a check of the
conventions. -/
theorem besselJ_half {x : ℝ} (hx : 0 < x) : besselJ (1 / 2) x = √(2 * x / π) * (sin x / x) := by
  have h := besselJ_add_half 0 hx.le
  rwa [Nat.cast_zero, zero_add, sphericalBesselJ_zero_eq hx.ne'] at h

/-- For `x > 0`, `J_{l+1/2}` vanishes exactly where `j_l` does. -/
theorem besselJ_add_half_eq_zero_iff (l : ℕ) {x : ℝ} (hx : 0 < x) :
    besselJ (l + 1 / 2) x = 0 ↔ sphericalBesselJ l x = 0 := by
  rw [besselJ_add_half l hx.le, mul_eq_zero, or_iff_right]
  positivity

/-- For `x > 0`, `J_{l+1/2}` is positive exactly where `j_l` is. -/
theorem besselJ_add_half_pos_iff (l : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < besselJ (l + 1 / 2) x ↔ 0 < sphericalBesselJ l x := by
  rw [besselJ_add_half l hx.le]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- `J_{l+1/2}` is positive on `(0, √(l(l+1))]`. In particular its first positive zero exceeds
`√(l(l+1))`. -/
theorem besselJ_add_half_pos_of_sq_le {l : ℕ} {x : ℝ} (hx : 0 < x) (hxl : x ^ 2 ≤ l * (l + 1)) :
    0 < besselJ (l + 1 / 2) x :=
  (besselJ_add_half_pos_iff l hx).mpr (sphericalBesselJ_pos_of_sq_le hx hxl)

/-- `J_{l+1/2}` and `J_{l+3/2}` have no common positive zero. -/
theorem besselJ_add_three_halves_ne_zero_of_eq_zero {l : ℕ} {x : ℝ} (hx : 0 < x)
    (h : besselJ (l + 1 / 2) x = 0) : besselJ (l + 3 / 2) x ≠ 0 := by
  rw [besselJ_add_three_halves l hx.le]
  exact mul_ne_zero (by positivity)
    (sphericalBesselJ_succ_ne_zero_of_eq_zero hx.ne' ((besselJ_add_half_eq_zero_iff l hx).mp h))

/-- **The positive zeros of `J_{l+1/2}` are simple**: at a zero `x > 0` the derivative is
`-J_{l+3/2}(x)`, which is not zero. -/
theorem deriv_besselJ_add_half_ne_zero_of_eq_zero {l : ℕ} {x : ℝ} (hx : 0 < x)
    (h : besselJ (l + 1 / 2) x = 0) : deriv (besselJ (l + 1 / 2)) x ≠ 0 := by
  rw [(hasDerivAt_besselJ _ hx).deriv, h, mul_zero, zero_sub, neg_ne_zero,
    show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring]
  exact besselJ_add_three_halves_ne_zero_of_eq_zero hx h

end PDE.Analysis.SpecialFunctions
