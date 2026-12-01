/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Bessel functions of the first kind: series, derivative and Bessel's equation

## Motivation

Lemma 4 of Hou, Wang and Yang writes the Stokes modes of the ball with `J_{l+1/2}`, and their
Remark 13 and Section 7.5 use its derivative and its three-term recurrence. Mathlib defines
`Complex.besselJ a x` and proves the recurrence. What are its power series, its derivative and
its differential equation?

## The idea

Mathlib's definition is `J_a(x) = (x/2)^a F(a + 1; -(x/2)²)`, where
`F(b; z) = ∑ zⁿ / (n! Γ(b + n))` is the regularized hypergeometric function `₀F₁`. Reading the
definition gives the power series of `J_a`. Differentiating `F` term by term gives
`F(b; ·)' = F(b + 1; ·)`, because `(n + 1) / ((n + 1)! Γ(b + n + 1)) = 1 / (n! Γ(b + 1 + n))`.
The product rule then gives `J_a' = (a / x) J_a - J_{a+1}` away from the branch cut of `(x/2)^a`,
and Mathlib's recurrence `2 a J_a = x J_{a-1} + x J_{a+1}` turns it into
`J_a' = J_{a-1} - (a / x) J_a`. The two formulas are a first-order system for `J_a` and
`J_{a+1}`, and eliminating `J_{a+1}` is Bessel's equation.

For a real order `ν` and `x ≥ 0` every term of the series is real, so `J_ν(x)` is real.
`Real.besselJ ν x` is this number, and the complex statements restrict to it.

## Main results

All of them hold for every order (scope: all), complex or real.

* `Complex.hasSum_besselJ`, `Real.hasSum_besselJ`: the power series (DLMF 10.2.2), at every
  complex `x`, respectively at every real `x ≥ 0`.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton`: `d/dz ₀F₁(; b; z) = ₀F₁(; b + 1; z)`.
* `Complex.hasDerivAt_besselJ`, `Complex.hasDerivAt_besselJ_sub_one`, `Real.hasDerivAt_besselJ`,
  `Real.hasDerivAt_besselJ_sub_one`: `J_a' = (a / x) J_a - J_{a+1} = J_{a-1} - (a / x) J_a`
  (DLMF 10.6.2), on the slit plane, respectively for `x > 0`.
* `bessel_ode_of_ladder`: the two ladder relations imply Bessel's equation, over any
  nontrivially normed field.
* `Complex.besselJ_ode`, `Real.besselJ_ode`: Bessel's equation (DLMF 10.2.1).
* `Real.besselJ`, `Complex.besselJ_ofReal`: the real Bessel function, and that it is the complex
  one at `x ≥ 0`.
* `Real.two_mul_self_mul_besselJ`: the recurrence (DLMF 10.6.1) for real orders and every real
  `x`.

## Relations

Everything is built on Mathlib's `Complex.besselJ`, `Complex.regularizedHGFun` and
`Complex.two_mul_self_mul_besselJ`; there is no second definition of `J`.
`Complex.hasSum_besselJ` is the general form of SymLean's
`CAS.Analysis.SpecialFunctions.Bessel.hasSum_besselJ_nat` (natural orders), and the `example`
after `Complex.besselJ_ode` derives that statement from it. `Real.hasDerivAt_besselJ_sub_one` is
the identity of Remark 13 of the paper, for every order. The module `HalfInteger` of this folder
uses `Real.hasSum_besselJ` to prove `J_{l+1/2}(x) = √(2x/π) j_l(x)` for LeanPDE's
`sphericalBesselJ`.

## What stays open

The zeros of `J_ν` for a general real order (positivity before the first zero, simplicity,
interlacing) are not treated. For half-integer orders positivity and simplicity follow from
LeanPDE's results on `j_l`, in the module `HalfInteger`, and the zeros are listed in
`SphericalBessel/ZeroSequence`. For integer orders the derivative and the equation are not
stated on the negative axis and at `0`, where `J_n` is analytic. At `x = 0` and an order `a ≠ 0`
the value of the series is `0`, by Mathlib's convention `0 ^ a = 0`; for `Re a < 0` and `a` not
an integer the function is unbounded there. The Bessel function of the second kind is not
defined.

## References

* NIST Digital Library of Mathematical Functions, §10.2 and §10.6, <https://dlmf.nist.gov/10>.
* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.3) and Lemma 4, p. 62; the
  recurrence on p. 69; Remark 13, p. 77; the series on p. 78.
-/

@[expose] public noncomputable section

open scoped Nat

namespace Complex

/-- **The power series of `J_a`** (DLMF 10.2.2), for every complex order `a` and argument `x`:
`J_a(x) = (x/2)^a ∑ (-1)^k (x/2)^(2k) / (k! Γ(a + k + 1))`. -/
theorem hasSum_besselJ (a x : ℂ) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ a * ((-1) ^ k * (x / 2) ^ (2 * k) / (k ! * Gamma (a + k + 1))))
      (besselJ a x) := by
  have hs := (regularizedHGFunSeries 0 {a + 1}).hasSum (x := -(x / 2) ^ 2) (by simp)
  simp only [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq] at hs
  convert hs.mul_left ((x / 2) ^ a) using 1
  · funext k
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul]
    rw [neg_pow ((x / 2) ^ 2), ← pow_mul, show a + 1 + k = a + k + 1 by ring]
    ring
  · rfl

/-- The regularized hypergeometric function is the sum of its series. -/
theorem regularizedHGFun_eq_tsum (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun a b z = ∑' n, z ^ n * regularizedHGFunCoeff a b n := by
  simp [regularizedHGFun, FormalMultilinearSeries.sum]

/-- The coefficients of `₀F₁(; b; z)` shift with the parameter:
`(n + 1) c_{n+1}(b) = c_n(b + 1)`. -/
theorem add_one_mul_regularizedHGFunCoeff_zero_singleton (b : ℂ) (n : ℕ) :
    (n + 1) * regularizedHGFunCoeff 0 {b} (n + 1) = regularizedHGFunCoeff 0 {b + 1} n := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show b + ((n : ℂ) + 1) = b + 1 + n by ring, mul_assoc, one_div, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul, one_div]

/-- **The derivative of `₀F₁`**: `d/dz ₀F₁(; b; z) = ₀F₁(; b + 1; z)` in the regularized form, at
every complex `b` and `z`. The series is differentiated term by term. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  set R : ℝ := ‖z‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hshift (n : ℕ) (y : ℂ) : ((n + 1 : ℕ) : ℂ) * y ^ n * regularizedHGFunCoeff 0 {b} (n + 1) =
      y ^ n * regularizedHGFunCoeff 0 {b + 1} n := by
    rw [mul_right_comm, Nat.cast_succ, add_one_mul_regularizedHGFunCoeff_zero_singleton, mul_comm]
  have hu : Summable fun n : ℕ ↦ n * R ^ (n - 1) * ‖regularizedHGFunCoeff 0 {b} n‖ := by
    rw [← summable_nat_add_iff 1]
    convert (summable_pow_mul_regularizedHGFunCoeff_zero (b := {b + 1}) (R : ℂ)).norm using 2 with n
    rw [← hshift, norm_mul, norm_mul, norm_pow, norm_natCast, Complex.norm_of_nonneg hR.le,
      Nat.add_sub_cancel]
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n y ↦ y ^ n * regularizedHGFunCoeff 0 {b} n)
    (g' := fun n y ↦ n * y ^ (n - 1) * regularizedHGFunCoeff 0 {b} n) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (fun n y _ ↦ ?_) (fun n y hy ↦ ?_)
    (Metric.mem_ball_self hR) (summable_pow_mul_regularizedHGFunCoeff_zero 0) (y := z)
    (by simp [hRdef])
  · have hsum : Summable fun n : ℕ ↦ (n : ℂ) * z ^ (n - 1) * regularizedHGFunCoeff 0 {b} n :=
      .of_norm_bounded hu fun n ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_natCast]
        gcongr
        linarith
    rw [hsum.tsum_eq_zero_add] at h
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel, hshift] at h
    rw [regularizedHGFun_eq_tsum, funext (regularizedHGFun_eq_tsum 0 {b})]
    exact h
  · simpa using (hasDerivAt_pow n y).mul_const (regularizedHGFunCoeff 0 {b} n)
  · rw [norm_mul, norm_mul, norm_pow, norm_natCast]
    gcongr
    exact (mem_ball_zero_iff.mp hy).le

/-- **The derivative of `J_a` through `J_{a+1}`** (DLMF 10.6.2):
`J_a'(x) = (a / x) J_a(x) - J_{a+1}(x)` off the branch cut, for every complex order. -/
theorem hasDerivAt_besselJ (a : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (besselJ a) (a / x * besselJ a x - besselJ (a + 1) x) x := by
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have h2 : x / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hx ⊢
    simpa using hx
  have hd : HasDerivAt (fun y : ℂ ↦ y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hF : HasDerivAt (fun y : ℂ ↦ regularizedHGFun 0 {a + 1} (-(y / 2) ^ 2))
      (regularizedHGFun 0 {a + 1 + 1} (-(x / 2) ^ 2) * -(x / 2)) x := by
    convert (hasDerivAt_regularizedHGFun_zero_singleton (a + 1) (-(x / 2) ^ 2)).comp x
      (hd.pow 2).neg using 1
    · rfl
    · rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
      ring
  refine ((hd.cpow_const (c := a) h2).mul hF).congr_deriv ?_
  have h20 : x / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
  simp only [besselJ, cpow_sub _ _ h20, cpow_add _ _ h20, cpow_one]
  field_simp
  ring

/-- **The derivative of `J_a` through `J_{a-1}`** (DLMF 10.6.2):
`J_a'(x) = J_{a-1}(x) - (a / x) J_a(x)` off the branch cut, for every complex order. -/
theorem hasDerivAt_besselJ_sub_one (a : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (besselJ a) (besselJ (a - 1) x - a / x * besselJ a x) x := by
  refine (hasDerivAt_besselJ a hx).congr_deriv ?_
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have h := two_mul_self_mul_besselJ a x
  field_simp
  linear_combination h

/-- **Bessel's equation from the two ladder relations.** If on an open set `f' = (a / x) f - g` and
`g' = f - ((a + 1) / x) g`, then `x² f'' + x f' + (x² - a²) f = 0` at every nonzero point of the
set. This is the one computation behind Bessel's equation for complex and for real arguments. -/
theorem _root_.bessel_ode_of_ladder {𝕜 : Type*} [NontriviallyNormedField 𝕜] {s : Set 𝕜}
    (hs : IsOpen s) {a : 𝕜} {f g : 𝕜 → 𝕜}
    (hf : ∀ x ∈ s, HasDerivAt f (a / x * f x - g x) x)
    (hg : ∀ x ∈ s, HasDerivAt g (f x - (a + 1) / x * g x) x) {x : 𝕜} (hx : x ∈ s) (hx0 : x ≠ 0) :
    x ^ 2 * deriv (deriv f) x + x * deriv f x + (x ^ 2 - a ^ 2) * f x = 0 := by
  have hderiv : deriv f =ᶠ[nhds x] fun y ↦ a / y * f y - g y := by
    filter_upwards [hs.mem_nhds hx] with y hy using (hf y hy).deriv
  have h2 : HasDerivAt (fun y ↦ a / y * f y - g y)
      (-a / x ^ 2 * f x + a / x * (a / x * f x - g x) - (f x - (a + 1) / x * g x)) x := by
    have hinv : HasDerivAt (fun y : 𝕜 ↦ a / y) (-a / x ^ 2) x := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hx0).const_mul a
    exact (hinv.mul (hf x hx)).sub (hg x hx)
  rw [hderiv.deriv_eq, h2.deriv, (hf x hx).deriv]
  field_simp
  ring

/-- **Bessel's equation** (DLMF 10.2.1): `x² J_a'' + x J_a' + (x² - a²) J_a = 0` off the branch
cut, for every complex order `a`. -/
theorem besselJ_ode (a : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    x ^ 2 * deriv (deriv (besselJ a)) x + x * deriv (besselJ a) x +
      (x ^ 2 - a ^ 2) * besselJ a x = 0 :=
  bessel_ode_of_ladder isOpen_slitPlane (fun _ hy ↦ hasDerivAt_besselJ a hy)
    (fun y hy ↦ by simpa using hasDerivAt_besselJ_sub_one (a + 1) hy) hx (slitPlane_ne_zero hx)

/-- The series of `J_n` at a natural order, as SymLean's
`CAS.Analysis.SpecialFunctions.Bessel.hasSum_besselJ_nat` states it, is the case `a = n` of
`hasSum_besselJ`. -/
example (n : ℕ) (x : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (x / 2) ^ (2 * k + n) / ((k ! : ℂ) * (n + k)!))
      (besselJ n x) := by
  convert hasSum_besselJ n x using 2 with k
  rw [cpow_natCast, ← Nat.cast_add, Gamma_nat_eq_factorial, pow_add]
  ring

end Complex

namespace Real

/-- The Bessel function of the first kind `J_ν(x)` of real order at a real argument, as the real
part of `Complex.besselJ`. For `0 ≤ x` it is the value itself (`Complex.besselJ_ofReal`). For
`x < 0` and an order that is not an integer the complex value is in general not real, and this
is only its real part. -/
def besselJ (ν x : ℝ) : ℝ :=
  (Complex.besselJ ν x).re

/-- The terms of the complex series of `J_ν(x)` at real `ν` and `0 ≤ x` are real. -/
private theorem ofReal_besselJ_term (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (((x / 2) ^ ν * ((-1) ^ k * (x / 2) ^ (2 * k) / (k ! * Gamma (ν + k + 1))) : ℝ) : ℂ) =
      ((x : ℂ) / 2) ^ (ν : ℂ) *
        ((-1) ^ k * ((x : ℂ) / 2) ^ (2 * k) / (k ! * Complex.Gamma (ν + k + 1))) := by
  rw [show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast [Complex.ofReal_cpow (div_nonneg hx zero_le_two)]
  rfl

/-- **The power series of `J_ν`** at a real order and `0 ≤ x` (DLMF 10.2.2):
`J_ν(x) = (x/2)^ν ∑ (-1)^k (x/2)^(2k) / (k! Γ(ν + k + 1))`. -/
theorem hasSum_besselJ (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ ν * ((-1) ^ k * (x / 2) ^ (2 * k) / (k ! * Gamma (ν + k + 1))))
      (besselJ ν x) := by
  have h := Complex.hasSum_besselJ ν x
  simp only [← ofReal_besselJ_term ν hx] at h
  exact ((Complex.hasSum_iff _ _).mp h).1

/-- At a real order and `0 ≤ x` the complex Bessel function is real: it is `Real.besselJ`. -/
theorem _root_.Complex.besselJ_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselJ ν x = (besselJ ν x : ℂ) := by
  have h := Complex.hasSum_besselJ ν x
  simp only [← ofReal_besselJ_term ν hx] at h
  exact Complex.ext rfl (((Complex.hasSum_iff _ _).mp h).2.unique hasSum_zero)

/-- The complex Bessel function of order `ν + 1` at `0 ≤ x`, with the order written as a sum. -/
private theorem besselJ_ofReal_add_one (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselJ (ν + 1) x = (besselJ (ν + 1) x : ℂ) := by
  simpa using Complex.besselJ_ofReal (ν + 1) hx

/-- **The three-term recurrence** (DLMF 10.6.1) at a real order and every real `x`:
`2 ν J_ν(x) = x J_{ν-1}(x) + x J_{ν+1}(x)`. It is the real part of the complex recurrence; for
`x < 0` the three values are real parts only. -/
theorem two_mul_self_mul_besselJ (ν x : ℝ) :
    2 * ν * besselJ ν x = x * besselJ (ν - 1) x + x * besselJ (ν + 1) x := by
  have h := congrArg Complex.re (Complex.two_mul_self_mul_besselJ (ν : ℂ) (x : ℂ))
  have e1 : ((ν - 1 : ℝ) : ℂ) = (ν : ℂ) - 1 := by push_cast; rfl
  have e2 : ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 := by push_cast; rfl
  simp only [besselJ, e1, e2]
  have h2 : ((2 : ℂ) * (ν : ℂ)) = ((2 * ν : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  exact h

/-- **The derivative of `J_ν` through `J_{ν+1}`** (DLMF 10.6.2), at a real order and `0 < x`:
`J_ν'(x) = (ν / x) J_ν(x) - J_{ν+1}(x)`. -/
theorem hasDerivAt_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) (ν / x * besselJ ν x - besselJ (ν + 1) x) x := by
  refine (Complex.hasDerivAt_besselJ ν (x := x) (by simp [hx])).real_of_complex.congr_deriv ?_
  rw [Complex.besselJ_ofReal ν hx.le, besselJ_ofReal_add_one ν hx.le, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- **The derivative of `J_ν` through `J_{ν-1}`** (DLMF 10.6.2), at a real order and `0 < x`:
`J_ν'(x) = J_{ν-1}(x) - (ν / x) J_ν(x)`. -/
theorem hasDerivAt_besselJ_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) x - ν / x * besselJ ν x) x := by
  refine (hasDerivAt_besselJ ν hx).congr_deriv ?_
  have h := two_mul_self_mul_besselJ ν x
  field_simp
  linear_combination h

/-- **Bessel's equation** (DLMF 10.2.1) at a real order and `0 < x`:
`x² J_ν'' + x J_ν' + (x² - ν²) J_ν = 0`. -/
theorem besselJ_ode (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselJ ν)) x + x * deriv (besselJ ν) x +
      (x ^ 2 - ν ^ 2) * besselJ ν x = 0 :=
  bessel_ode_of_ladder isOpen_Ioi (fun _ hy ↦ hasDerivAt_besselJ ν hy)
    (fun y hy ↦ by simpa using hasDerivAt_besselJ_sub_one (ν + 1) hy) hx hx.ne'

end Real
