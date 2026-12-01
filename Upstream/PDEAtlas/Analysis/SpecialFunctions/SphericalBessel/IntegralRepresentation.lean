/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.SpecialFunctions.Legendre.Orthogonality
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Uniqueness
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Bessel.HalfInteger
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The Legendre integral of the spherical Bessel functions

## Motivation

Section 7.5 of Hou, Wang and Yang bounds the radial factor `J_{l+1/2}(r) / √r` of the ball modes
and all its derivatives through the integral
`J_{l+1/2}(r) / √r = (i^{-l} / √(2π)) ∫_{-1}^{1} e^{irt} P_l(t) dt`, their (7.3). Is this
representation true, and which bound of the derivatives does it give?

## The idea

The real form is: for every degree `l`, every phase `ψ` and every real `z`,

`∫_{-1}^{1} cos (z t + ψ) P_l(t) dt = 2 cos (ψ + lπ/2) j_l(z)`.

Call the left side `g(z)`. One may differentiate under the integral sign. Each derivative in `z`
multiplies the integrand by `t` and adds `π/2` to the phase. With the Legendre equation
`((1 - t²) P_l')' = -l(l+1) P_l`, the function
`t ↦ (1 - t²) (cos (z t + ψ) P_l'(t) + z sin (z t + ψ) P_l(t))` has the derivative
`((z² (1 - t²) - l(l+1)) cos (z t + ψ) - 2 z t sin (z t + ψ)) P_l(t)`, and it vanishes at
`t = ±1`. Integrating over `[-1, 1]` gives the spherical Bessel equation
`z² g'' + 2 z g' + (z² - l(l+1)) g = 0`. Since `g'` is bounded, `g = c j_l` on `(0, ∞)`, by the
uniqueness of the solution that is regular at the origin.

The constant comes from the derivatives of order `l` at `z = 0`. On the left
`g⁽ˡ⁾(0) = cos (ψ + lπ/2) ∫ t^l P_l(t) dt`, and `∫ t^l P_l = 2 l!/(2l+1)‼` because `P_l` is
orthogonal to the polynomials of smaller degree and has the leading coefficient `C(2l, l)/2^l`.
On the right `j_l⁽ˡ⁾(0) = l!/(2l+1)‼`. So `c = 2 cos (ψ + lπ/2)`. The value at `z = 0` follows by
continuity, and negative `z` because the cosine is even.

The phases `ψ = 0` and `ψ = -π/2` give `∫ e^{izt} P_l(t) dt = 2 i^l j_l(z)`. Differentiating `k`
times gives `2 j_l⁽ᵏ⁾(z) = ∫ cos (z t + (k - l) π/2) t^k P_l(t) dt`, hence
`2 |j_l⁽ᵏ⁾(z)| ≤ ∫ |t|^k |P_l(t)| dt ≤ √(2/(2k+1)) √(2/(2l+1))` by the Cauchy-Schwarz
inequality. With `J_{l+1/2}(r) = √(2r/π) j_l(r)` these are (7.3) and the bound printed after it.

## Main results

* `PDE.Analysis.sq_integral_mul_mul_le`, `sq_integral_mul_le_integral_sq_mul_integral_sq` (all
  continuous functions on an interval): the Cauchy-Schwarz inequality, with and without a weight.
* `PDE.Analysis.hasDerivAt_integral_cos_mul`, `iteratedDeriv_integral_cos_mul` (all continuous
  weights, all intervals): the derivatives in `z` of `∫ cos (z t + ψ) w(t) dt`.
* `leadingCoeff_legendre`, `integral_pow_mul_legendre` (all `l`): the leading coefficient
  `C(2l, l)/2^l` of `P_l` and the moment `∫ t^l P_l = 2 l!/(2l+1)‼`.
* `iteratedDeriv_sphericalBesselJ_self_zero` (all `l`): `j_l⁽ˡ⁾(0) = l!/(2l+1)‼`.
* `integral_cos_mul_legendre` (all `l`, all real `ψ`, `z`): the real form above.
  `integral_cos_sub_mul_legendre` is the phase `ψ = -lπ/2`, where the right side is `2 j_l(z)`.
* `integral_exp_mul_legendre` (all `l`, all real `z`): `∫ e^{izt} P_l(t) dt = 2 i^l j_l(z)`, the
  display before (7.3) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 69).
* `integral_cos_mul_pow_mul_legendre` (all `l`, `k`, all real `ψ`, `z`): every derivative of
  `j_l` as an integral.
* `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt` (all `l`, `k`, all real `z`):
  `|j_l⁽ᵏ⁾(z)| ≤ 1/√((2k+1)(2l+1))`.
* `besselJ_add_half_div_sqrt_eq_integral` (all `l`, all `r > 0`): (7.3) as printed.
* `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le` (all `l`, `k`, all real `r`) and
  `abs_iteratedDeriv_besselJ_add_half_div_sqrt_le` (all `l`, `k`, all `r > 0`): the bound
  `√2/√(π(2k+1)(2l+1))` printed after (7.3), for the smooth function `√(2/π) j_l` on the line and
  for `r ↦ J_{l+1/2}(r)/√r` on `r > 0`.

## Relations

The equation for `g` is closed by `eq_smul_sphericalBesselJ_of_ode_of_bounded` of
`SphericalBessel.Uniqueness`. The Legendre side uses `legendre_equation` of SymLean and
`integral_legendre_mul_eq_zero_of_degree_lt`, `integral_legendre_mul_self` of
`Legendre.Orthogonality`. The link with Mathlib's Bessel function is `besselJ_add_half` of
`Bessel.HalfInteger`. `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt` strengthens
`abs_iteratedDeriv_sphericalBesselJ_le` of `SphericalBessel.Bounds` (the bound `1`), and for
`k = 0` it is `two_mul_add_one_mul_sq_sphericalBesselJ_le` of that module.
`sq_integral_mul_mul_le` is the general form of `sq_integral_eval_mul_eval_le` and
`sq_integral_eval_mul_eval_mul_le` of `PDE.Analysis.MeasureTheory.IntervalIntegral`, which are
the cases of two polynomials on `[0, 1]` with the weights `1` and `r`. The bounds of `U^Y`, `U^X`
and `U^Z` in Section 7.5 of the paper are consequences of the last two results.

## What stays open

The paper obtains the integral from the plane-wave expansion
`e^{izt} = ∑ₙ (2n+1) iⁿ j_n(z) P_n(t)` and the orthogonality of the Legendre polynomials. The
expansion is not proved here: the integral is proved directly, through the differential equation.
The function `r ↦ J_{l+1/2}(r)/√r` is treated for `r > 0` only, where it is `√(2/π) j_l(r)`.
Sharpness of the derivative bound is not discussed.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Section 7.5, pp. 68-69: the
  plane-wave expansion, the integral of `e^{izt} P_l(t)`, (7.3) and the bound that follows it.
* NIST Digital Library of Mathematical Functions, §10.54 Integral Representations,
  <https://dlmf.nist.gov/10.54>: the Legendre integral of `j_n`.
-/

@[expose] public section

open Real Set Polynomial
open scoped Nat

namespace PDE.Analysis

/-! ### The Cauchy-Schwarz inequality on an interval -/

/-- **The Cauchy-Schwarz inequality with a weight, on an interval.** For `a ≤ b`, continuous
`f`, `g` and a continuous weight `ρ` that is nonnegative on `[a, b]`,
`(∫ f g ρ)² ≤ (∫ f² ρ) (∫ g² ρ)`. The integral of `(s f - g)² ρ` is a quadratic polynomial in `s`
without negative values, so its discriminant is not positive. -/
theorem sq_integral_mul_mul_le {f g ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (hρ : Continuous ρ) (hρ0 : ∀ t ∈ Icc a b, 0 ≤ ρ t) :
    (∫ t in a..b, f t * g t * ρ t) ^ 2 ≤
      (∫ t in a..b, f t ^ 2 * ρ t) * ∫ t in a..b, g t ^ 2 * ρ t := by
  set A := ∫ t in a..b, f t ^ 2 * ρ t
  set B := ∫ t in a..b, f t * g t * ρ t
  set D := ∫ t in a..b, g t ^ 2 * ρ t
  have key : ∀ s : ℝ, 0 ≤ A * (s * s) + (-2 * B) * s + D := by
    intro s
    have hnn : 0 ≤ ∫ t in a..b, (s * f t - g t) ^ 2 * ρ t :=
      intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg (sq_nonneg _) (hρ0 t ht)
    have e : (fun t ↦ (s * f t - g t) ^ 2 * ρ t) = fun t ↦
        (s * s) * (f t ^ 2 * ρ t) + (-2 * s) * (f t * g t * ρ t) + g t ^ 2 * ρ t := by
      funext t
      ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    · linarith
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

/-- **The Cauchy-Schwarz inequality on an interval.** For `a ≤ b` and continuous `f`, `g`,
`(∫ f g)² ≤ (∫ f²) (∫ g²)`. This is `sq_integral_mul_mul_le` with the weight `1`. -/
theorem sq_integral_mul_le_integral_sq_mul_integral_sq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * ∫ t in a..b, g t ^ 2 := by
  have h := sq_integral_mul_mul_le (ρ := fun _ ↦ 1) hab hf hg continuous_const
    fun _ _ ↦ zero_le_one
  simpa only [mul_one] using h

/-! ### Integrals of a cosine against a weight, as functions of the frequency -/

/-- **Differentiation under the integral sign for a cosine kernel.** For a continuous weight
`w` and all real `a`, `b`, `ψ`, the function `z ↦ ∫ t in a..b, cos (z t + ψ) w(t)` has at every
`z` the derivative `∫ t in a..b, cos (z t + ψ + π/2) t w(t)`. The derivative in `z` of the
integrand is `-sin (z t + ψ) t w(t)`, which is dominated by `|t w(t)|`. So the derivative is an
integral of the same form, with the phase `ψ + π/2` and the weight `t w(t)`. -/
theorem hasDerivAt_integral_cos_mul {w : ℝ → ℝ} (hw : Continuous w) (a b ψ z : ℝ) :
    HasDerivAt (fun z ↦ ∫ t in a..b, cos (z * t + ψ) * w t)
      (∫ t in a..b, cos (z * t + (ψ + π / 2)) * (t * w t)) z := by
  have hF : ∀ x : ℝ, Continuous fun t ↦ cos (x * t + ψ) * w t := fun x ↦ by fun_prop
  have hF' : ∀ x : ℝ, Continuous fun t ↦ cos (x * t + (ψ + π / 2)) * (t * w t) :=
    fun x ↦ by fun_prop
  have hb : Continuous fun t ↦ |t * w t| := (continuous_id.mul hw).abs
  have hderiv : ∀ t x : ℝ, HasDerivAt (fun x ↦ cos (x * t + ψ) * w t)
      (cos (x * t + (ψ + π / 2)) * (t * w t)) x := by
    intro t x
    have h1 : HasDerivAt (fun y : ℝ ↦ y * t + ψ) t x := (hasDerivAt_mul_const t).add_const ψ
    refine (h1.cos.mul_const (w t)).congr_deriv ?_
    rw [← add_assoc, cos_add_pi_div_two]
    ring
  have hbound : ∀ t x : ℝ, ‖cos (x * t + (ψ + π / 2)) * (t * w t)‖ ≤ |t * w t| := by
    intro t x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := MeasureTheory.volume) (F := fun (x t : ℝ) ↦ cos (x * t + ψ) * w t)
    (F' := fun (x t : ℝ) ↦ cos (x * t + (ψ + π / 2)) * (t * w t))
    (bound := fun t ↦ |t * w t|) (a := a) (b := b) (x₀ := z) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hF x).aestronglyMeasurable)
    ((hF z).intervalIntegrable a b) (hF' z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ x _ ↦ hbound t x) (hb.intervalIntegrable a b)
    (Filter.Eventually.of_forall fun t _ x _ ↦ hderiv t x)).2

/-- For a continuous weight `w` and all real `a`, `b`, `ψ`, the function
`z ↦ ∫ t in a..b, cos (z t + ψ) w(t)` is continuous, because it is differentiable. -/
theorem continuous_integral_cos_mul {w : ℝ → ℝ} (hw : Continuous w) (a b ψ : ℝ) :
    Continuous fun z ↦ ∫ t in a..b, cos (z * t + ψ) * w t :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_integral_cos_mul hw a b ψ z).continuousAt

/-- **Every derivative of a cosine integral.** For a continuous weight `w`, all real `a`, `b`,
`ψ` and every order `k`, the `k`-th derivative of `z ↦ ∫ t in a..b, cos (z t + ψ) w(t)` is
`z ↦ ∫ t in a..b, cos (z t + ψ + kπ/2) t^k w(t)`. This is `hasDerivAt_integral_cos_mul`,
applied `k` times. -/
theorem iteratedDeriv_integral_cos_mul {w : ℝ → ℝ} (hw : Continuous w) (a b ψ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun z ↦ ∫ t in a..b, cos (z * t + ψ) * w t) =
      fun z ↦ ∫ t in a..b, cos (z * t + (ψ + k * (π / 2))) * (t ^ k * w t) := by
  induction k generalizing w ψ with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  | succ k ih =>
    have hd : deriv (fun z ↦ ∫ t in a..b, cos (z * t + ψ) * w t) =
        fun z ↦ ∫ t in a..b, cos (z * t + (ψ + π / 2)) * (t * w t) :=
      funext fun z ↦ (hasDerivAt_integral_cos_mul hw a b ψ z).deriv
    have hψ : ψ + π / 2 + (k : ℝ) * (π / 2) = ψ + ((k + 1 : ℕ) : ℝ) * (π / 2) := by
      push_cast
      ring
    rw [iteratedDeriv_succ', hd, ih (w := fun t ↦ t * w t) (continuous_id.mul hw) (ψ + π / 2)]
    funext z
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hψ]
    ring

/-- For `a ≤ b`, a continuous weight `w` and all real `ψ`, `z`,
`|∫ t in a..b, cos (z t + ψ) w(t)| ≤ ∫ t in a..b, |w(t)|`, because `|cos| ≤ 1`. -/
theorem abs_integral_cos_mul_le {w : ℝ → ℝ} (hw : Continuous w) {a b : ℝ} (hab : a ≤ b)
    (ψ z : ℝ) : |∫ t in a..b, cos (z * t + ψ) * w t| ≤ ∫ t in a..b, |w t| := by
  have hc : Continuous fun t ↦ cos (z * t + ψ) * w t := by fun_prop
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable _ _)
    (hw.abs.intervalIntegrable _ _) fun t _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

end PDE.Analysis

namespace PDE.Analysis.SpecialFunctions

open CAS.Analysis.SpecialFunctions

/-! ### The top coefficient and the top moment of the Legendre polynomials -/

/-- The leading coefficient of the Legendre polynomial `P_l` is `C(2l, l) / 2^l`, for every `l`.
It is the leading coefficient `(-1)^l C(2l, l)` of the shifted Legendre polynomial times the
factor `(-1/2)^l` of the substitution `(1 - x) / 2`. -/
theorem leadingCoeff_legendre (l : ℕ) :
    (legendre l).leadingCoeff = ((l + l).choose l : ℝ) / 2 ^ l := by
  have hq : (C (1 / 2 : ℝ) * (1 - X)).natDegree = 1 := by
    rw [natDegree_C_mul (by norm_num), natDegree_sub_eq_right_of_natDegree_lt (by simp)]
    exact natDegree_X
  have hq' : (C (1 / 2 : ℝ) * (1 - X)).leadingCoeff = -(1 / 2) := by
    rw [leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by simp)), leadingCoeff_X, mul_neg,
      mul_one]
  have hp : ((shiftedLegendre l).map (Int.castRingHom ℝ)).leadingCoeff =
      (-1) ^ l * ((l + l).choose l : ℝ) := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
      ← coeff_natDegree, natDegree_shiftedLegendre, coeff_shiftedLegendre]
    simp
  have hsq : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  rw [legendre, leadingCoeff_comp (by rw [hq]; exact one_ne_zero), hp, hq',
    natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
    natDegree_shiftedLegendre, neg_pow (1 / 2 : ℝ) l, one_div_pow]
  linear_combination (((l + l).choose l : ℝ) * (1 / 2 ^ l)) * hsq

/-- `(2l + 1)‼ 2^l = l! (2l + 1) C(2l, l)` as real numbers: both sides are `(2l + 1)! / l!`. -/
private theorem doubleFactorial_mul_two_pow (l : ℕ) :
    ((2 * l + 1)‼ : ℝ) * 2 ^ l = (l ! : ℝ) * ((2 * l + 1) * ((l + l).choose l : ℝ)) := by
  have hfac : ((2 * l + 1)! : ℝ) = ((2 * l + 1)‼ : ℕ) * (2 ^ l * l !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
    push_cast
    ring
  have hbin : ((2 * l + 1)! : ℝ) =
      (2 * l + 1) * (((l + l).choose l : ℕ) * ((l ! : ℝ) * l !)) := by
    rw [Nat.factorial_succ, two_mul l, ← Nat.add_choose_mul_factorial_mul_factorial l l]
    push_cast
    ring
  have hl : (l ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  exact mul_right_cancel₀ hl (by linear_combination hbin - hfac)

/-- **The top moment of the Legendre polynomial.** For every `l`,
`∫_{-1}^{1} t^l P_l(t) dt = 2 l! / (2l + 1)‼`. The polynomial `P_l` minus its leading term has
degree less than `l` and is orthogonal to `P_l`, so `∫ P_l² = a_l ∫ t^l P_l` with the leading
coefficient `a_l = C(2l, l) / 2^l`, and `∫ P_l² = 2 / (2l + 1)`. -/
theorem integral_pow_mul_legendre (l : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ l * (legendre l).eval t =
      2 * ((l ! : ℝ) / ((2 * l + 1)‼ : ℝ)) := by
  -- `P_l² = P_l (P_l - a_l t^l) + a_l t^l P_l`
  have hfun : ∀ t : ℝ, (legendre l).eval t * (legendre l).eval t =
      (legendre l).eval t * (legendre l).eraseLead.eval t +
        (legendre l).leadingCoeff * (t ^ l * (legendre l).eval t) := by
    intro t
    have h := congrArg (fun p : ℝ[X] ↦ p.eval t)
      (eraseLead_add_monomial_natDegree_leadingCoeff (legendre l))
    simp only [eval_add, eval_monomial, natDegree_legendre] at h
    linear_combination (-(legendre l).eval t) * h
  have horth : ∫ t in (-1 : ℝ)..1, (legendre l).eval t * (legendre l).eraseLead.eval t = 0 :=
    integral_legendre_mul_eq_zero_of_degree_lt
      ((degree_eraseLead_lt (legendre_ne_zero l)).trans_eq (degree_legendre l))
  have h := integral_legendre_mul_self l
  simp only [hfun] at h
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦
        (legendre l).eval t * (legendre l).eraseLead.eval t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦
        (legendre l).leadingCoeff * (t ^ l * (legendre l).eval t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, horth, zero_add, leadingCoeff_legendre,
    div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)] at h
  -- now `h : C(2l, l) m (2l + 1) = 2 · 2^l` for the moment `m`
  generalize (∫ t in (-1 : ℝ)..1, t ^ l * (legendre l).eval t) = m at h ⊢
  have hN := doubleFactorial_mul_two_pow l
  have hD : ((2 * l + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (2 : ℝ) ^ l ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hD]
  exact mul_right_cancel₀ h2 (by linear_combination m * hN + (l ! : ℝ) * h)

/-! ### The derivative of order `l` of `j_l` at the origin -/

/-- The derivative of order `l` of `j_l` at the origin is `l! / (2l + 1)‼`, for every `l`. By
Leibniz's rule for `j_l(x) = x^l g_l(x)`, only the term with all `l` derivatives on `x^l`
survives at `x = 0`, and `g_l(0) = 1 / (2l + 1)‼`. -/
theorem iteratedDeriv_sphericalBesselJ_self_zero (l : ℕ) :
    iteratedDeriv l (sphericalBesselJ l) 0 = (l ! : ℝ) / ((2 * l + 1)‼ : ℝ) := by
  have hf : sphericalBesselJ l = fun x ↦ x ^ l * reducedSphericalBesselJ l x :=
    funext fun x ↦ sphericalBesselJ_eq_pow_mul l x
  have h1 : ContDiffAt ℝ l (fun x : ℝ ↦ x ^ l) 0 := (contDiff_id.pow l).contDiffAt
  have h2 : ContDiffAt ℝ l (reducedSphericalBesselJ l) 0 :=
    (contDiff_reducedSphericalBesselJ l).contDiffAt
  rw [hf, iteratedDeriv_fun_mul h1 h2,
    Finset.sum_eq_single_of_mem l (Finset.self_mem_range_succ l)]
  · rw [iteratedDeriv_fun_pow_zero, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
      reducedSphericalBesselJ_zero]
    simp only [ite_true, Nat.cast_one, one_mul, mul_one_div]
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]

/-! ### The spherical Bessel equation for the cosine integral -/

/-- **The cosine integral of a Legendre-type polynomial solves the spherical Bessel equation.**
Let the real polynomial `P` satisfy `((1 - X²) P')' = -μ P`. Then for all real `ψ` and `z` the
function `g(z) = ∫_{-1}^{1} cos (z t + ψ) P(t) dt` satisfies `z² g'' + 2 z g' + (z² - μ) g = 0`,
where `g'` and `g''` are written as the integrals that `hasDerivAt_integral_cos_mul` gives. The
integrand of the left side is the derivative in `t` of
`(1 - t²) (cos (z t + ψ) P'(t) + z sin (z t + ψ) P(t))`, which vanishes at `t = ±1`. -/
theorem integral_cos_mul_eval_ode {P : ℝ[X]} {μ : ℝ}
    (hP : derivative ((1 - X ^ 2) * derivative P) = -C μ * P) (ψ z : ℝ) :
    z ^ 2 * (∫ t in (-1 : ℝ)..1, cos (z * t + (ψ + π / 2 + π / 2)) * (t * (t * P.eval t))) +
        2 * z * (∫ t in (-1 : ℝ)..1, cos (z * t + (ψ + π / 2)) * (t * P.eval t)) +
        (z ^ 2 - μ) * (∫ t in (-1 : ℝ)..1, cos (z * t + ψ) * P.eval t) = 0 := by
  -- the derivative in `t` of `(1 - t²) (cos (z t + ψ) P'(t) + z sin (z t + ψ) P(t))`
  have hW : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ cos (z * t + ψ) * ((1 - t ^ 2) * (derivative P).eval t) +
        z * sin (z * t + ψ) * ((1 - t ^ 2) * P.eval t))
      (z ^ 2 * (cos (z * t + (ψ + π / 2 + π / 2)) * (t * (t * P.eval t))) +
        2 * z * (cos (z * t + (ψ + π / 2)) * (t * P.eval t)) +
        (z ^ 2 - μ) * (cos (z * t + ψ) * P.eval t)) t := by
    intro t
    have harg : HasDerivAt (fun t : ℝ ↦ z * t + ψ) z t := (hasDerivAt_const_mul z).add_const ψ
    have hc : HasDerivAt (fun t : ℝ ↦ cos (z * t + ψ)) (-sin (z * t + ψ) * z) t := harg.cos
    have hs : HasDerivAt (fun t : ℝ ↦ z * sin (z * t + ψ)) (z * (cos (z * t + ψ) * z)) t :=
      harg.sin.const_mul z
    have hw : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
      refine ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    -- the Legendre equation: `((1 - t²) P'(t))' = -μ P(t)`
    have hQ : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * (derivative P).eval t) (-μ * P.eval t)
        t := by
      have h := Polynomial.hasDerivAt ((1 - X ^ 2) * derivative P) t
      rw [hP] at h
      simpa only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_neg, eval_C] using h
    have hR : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * P.eval t)
        (-(2 * t) * P.eval t + (1 - t ^ 2) * (derivative P).eval t) t :=
      hw.mul (P.hasDerivAt t)
    have h1 : HasDerivAt (fun t : ℝ ↦ cos (z * t + ψ) * ((1 - t ^ 2) * (derivative P).eval t))
        (-sin (z * t + ψ) * z * ((1 - t ^ 2) * (derivative P).eval t) +
          cos (z * t + ψ) * (-μ * P.eval t)) t := hc.mul hQ
    have h2 : HasDerivAt (fun t : ℝ ↦ z * sin (z * t + ψ) * ((1 - t ^ 2) * P.eval t))
        (z * (cos (z * t + ψ) * z) * ((1 - t ^ 2) * P.eval t) +
          z * sin (z * t + ψ) * (-(2 * t) * P.eval t + (1 - t ^ 2) * (derivative P).eval t))
        t := hs.mul hR
    have e1 : cos (z * t + (ψ + π / 2 + π / 2)) = -cos (z * t + ψ) := by
      rw [show z * t + (ψ + π / 2 + π / 2) = z * t + ψ + π by ring, cos_add_pi]
    have e2 : cos (z * t + (ψ + π / 2)) = -sin (z * t + ψ) := by
      rw [← add_assoc, cos_add_pi_div_two]
    refine (h1.add h2).congr_deriv ?_
    rw [e1, e2]
    ring
  -- integrate the derivative over `[-1, 1]`: the function vanishes at both ends
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t)
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  · exact hint.trans (by norm_num)
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### The Legendre integral -/

/-- For every degree `l`, every phase `ψ` and every `R`, the function
`x ↦ ∫_{-1}^{1} cos (x t + ψ) P_l(t) dt` is a constant multiple of `j_l` on `(0, R)`: it solves
the spherical Bessel equation there and its derivative is bounded. -/
private theorem exists_integral_cos_mul_legendre_eq (l : ℕ) (ψ R : ℝ) :
    ∃ c, ∀ x ∈ Ioo 0 R, ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t =
      c * sphericalBesselJ l x :=
  eq_smul_sphericalBesselJ_of_ode_of_bounded
    (f := fun x ↦ ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t)
    (f' := fun x ↦ ∫ t in (-1 : ℝ)..1, cos (x * t + (ψ + π / 2)) * (t * (legendre l).eval t))
    (f'' := fun x ↦ ∫ t in (-1 : ℝ)..1,
      cos (x * t + (ψ + π / 2 + π / 2)) * (t * (t * (legendre l).eval t)))
    (M := ∫ t in (-1 : ℝ)..1, |t * (legendre l).eval t|)
    (fun x _ ↦ hasDerivAt_integral_cos_mul (legendre l).continuous (-1) 1 ψ x)
    (fun x _ ↦ hasDerivAt_integral_cos_mul (w := fun t ↦ t * (legendre l).eval t)
      (by fun_prop) (-1) 1 (ψ + π / 2) x)
    (fun x _ ↦ integral_cos_mul_eval_ode (legendre_equation l) ψ x)
    (fun x _ ↦ abs_integral_cos_mul_le (w := fun t ↦ t * (legendre l).eval t) (by fun_prop)
      (by norm_num) (ψ + π / 2) x)

/-- The constant of `exists_integral_cos_mul_legendre_eq` is `2 cos (ψ + lπ/2)`: compare the
derivatives of order `l` of both sides, which agree on `(0, R)` and are continuous, at the
origin. -/
private theorem eq_two_mul_cos_of_integral_cos_mul_legendre_eq {l : ℕ} {ψ c R : ℝ} (hR : 0 < R)
    (hc : ∀ x ∈ Ioo 0 R, ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t =
      c * sphericalBesselJ l x) :
    c = 2 * cos (ψ + l * (π / 2)) := by
  -- the derivatives of order `l` agree on `(0, R)`
  have hD : ∀ x ∈ Ioo 0 R,
      ∫ t in (-1 : ℝ)..1, cos (x * t + (ψ + l * (π / 2))) * (t ^ l * (legendre l).eval t) =
        c * iteratedDeriv l (sphericalBesselJ l) x := by
    intro x hx
    have h := Set.EqOn.iteratedDeriv_of_isOpen
      (f := fun x ↦ ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t)
      (g := fun x ↦ c * sphericalBesselJ l x) (fun y hy ↦ hc y hy) isOpen_Ioo l hx
    rw [iteratedDeriv_integral_cos_mul (legendre l).continuous (-1) 1 ψ l,
      iteratedDeriv_const_mul_field] at h
    exact h
  -- both sides are continuous, so they agree at the origin
  have hcl := Set.EqOn.closure
    (f := fun x ↦ ∫ t in (-1 : ℝ)..1,
      cos (x * t + (ψ + l * (π / 2))) * (t ^ l * (legendre l).eval t))
    (g := fun x ↦ c * iteratedDeriv l (sphericalBesselJ l) x) (fun x hx ↦ hD x hx)
    (continuous_integral_cos_mul (w := fun t ↦ t ^ l * (legendre l).eval t) (by fun_prop)
      (-1) 1 (ψ + l * (π / 2)))
    (continuous_const.mul (ContDiff.continuous_iteratedDeriv' l (contDiff_sphericalBesselJ l)))
  have h0 : ∫ t in (-1 : ℝ)..1,
      cos (0 * t + (ψ + l * (π / 2))) * (t ^ l * (legendre l).eval t) =
        c * iteratedDeriv l (sphericalBesselJ l) 0 :=
    hcl (by rw [closure_Ioo hR.ne]; exact ⟨le_rfl, hR.le⟩)
  simp only [zero_mul, zero_add] at h0
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_legendre,
    iteratedDeriv_sphericalBesselJ_self_zero] at h0
  have hl : (0 : ℝ) < l ! := by exact_mod_cast Nat.factorial_pos l
  have hd : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  exact mul_right_cancel₀ (div_pos hl hd).ne' (by linear_combination -h0)

/-- **The Legendre integral of the spherical Bessel function.** For every degree `l`, every
phase `ψ` and every real `z`,
`∫_{-1}^{1} cos (z t + ψ) P_l(t) dt = 2 cos (ψ + lπ/2) j_l(z)`.
It is the real form of the integral behind (7.3) of Hou, Wang and Yang, and it writes `j_l` and
all its derivatives as integrals over `[-1, 1]`. The left side solves the spherical Bessel
equation in `z` and has a bounded derivative, so it is a multiple of `j_l` for `z > 0`. The
factor comes from the derivatives of order `l` at the origin. The case `z = 0` follows by
continuity and `z < 0` because the cosine is even. -/
theorem integral_cos_mul_legendre (l : ℕ) (ψ z : ℝ) :
    ∫ t in (-1 : ℝ)..1, cos (z * t + ψ) * (legendre l).eval t =
      2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l z := by
  -- positive frequencies: uniqueness for the spherical Bessel equation on `(0, x + 1)`
  have hpos : ∀ ψ x : ℝ, 0 < x →
      ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t =
        2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l x := by
    intro ψ x hx
    obtain ⟨c, hc⟩ := exists_integral_cos_mul_legendre_eq l ψ (x + 1)
    rw [hc x ⟨hx, lt_add_one x⟩,
      eq_two_mul_cos_of_integral_cos_mul_legendre_eq (add_pos hx zero_lt_one) hc]
  -- the frequency `0`: both sides are continuous
  have hnonneg : ∀ ψ x : ℝ, 0 ≤ x →
      ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t =
        2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l x := by
    intro ψ x hx
    have h := Set.EqOn.closure
      (f := fun x ↦ ∫ t in (-1 : ℝ)..1, cos (x * t + ψ) * (legendre l).eval t)
      (g := fun x ↦ 2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l x) (s := Ioi 0)
      (fun y hy ↦ hpos ψ y hy) (continuous_integral_cos_mul (legendre l).continuous (-1) 1 ψ)
      (continuous_const.mul (continuous_sphericalBesselJ l))
    rw [closure_Ioi] at h
    exact h hx
  -- negative frequencies: the cosine is even
  rcases le_or_gt 0 z with hz | hz
  · exact hnonneg ψ z hz
  · have h := hnonneg (-ψ) (-z) (neg_pos.mpr hz).le
    have hfun : (fun t : ℝ ↦ cos (-z * t + -ψ) * (legendre l).eval t) =
        fun t ↦ cos (z * t + ψ) * (legendre l).eval t :=
      funext fun t ↦ by rw [show -z * t + -ψ = -(z * t + ψ) by ring, cos_neg]
    have hsq : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hfun, sphericalBesselJ_neg,
      show -ψ + (l : ℝ) * (π / 2) = -(ψ + l * (π / 2)) + l * π by ring, cos_add_nat_mul_pi,
      cos_neg] at h
    rw [h]
    linear_combination (2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l z) * hsq

/-- **The Legendre integral with the phase `-lπ/2`.** For every `l` and every real `z`,
`∫_{-1}^{1} cos (z t - lπ/2) P_l(t) dt = 2 j_l(z)`. This is `integral_cos_mul_legendre` at the
phase where the factor `cos (ψ + lπ/2)` is `1`. -/
theorem integral_cos_sub_mul_legendre (l : ℕ) (z : ℝ) :
    ∫ t in (-1 : ℝ)..1, cos (z * t - l * π / 2) * (legendre l).eval t =
      2 * sphericalBesselJ l z := by
  have h := integral_cos_mul_legendre l (-(l * π / 2)) z
  rw [show -((l : ℝ) * π / 2) + l * (π / 2) = 0 by ring, cos_zero, mul_one] at h
  simpa only [sub_eq_add_neg] using h

/-- `i^l = cos (lπ/2) + i sin (lπ/2)`. -/
theorem I_pow_eq_cos_add_sin (l : ℕ) :
    Complex.I ^ l = (cos (l * (π / 2)) : ℝ) + (sin (l * (π / 2)) : ℝ) * Complex.I := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul (l : ℝ) 1 (π / 2), one_mul, cos_add_pi_div_two,
      sin_add_pi_div_two, Complex.ofReal_neg]
    linear_combination ((sin (l * (π / 2)) : ℝ) : ℂ) * Complex.I_mul_I

/-- **The Legendre integral in complex form.** For every `l` and every real `z`,
`∫_{-1}^{1} e^{izt} P_l(t) dt = 2 i^l j_l(z)`. This is the display before (7.3) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 69). The real part of the integrand is `cos (z t) P_l(t)` and the
imaginary part is `cos (z t - π/2) P_l(t)`, so `integral_cos_mul_legendre` at the phases `0` and
`-π/2` gives `2 (cos (lπ/2) + i sin (lπ/2)) j_l(z)`. -/
theorem integral_exp_mul_legendre (l : ℕ) (z : ℝ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * z * t) * (((legendre l).eval t : ℝ) : ℂ) =
      2 * Complex.I ^ l * (sphericalBesselJ l z : ℂ) := by
  have hfun : (fun t : ℝ ↦ Complex.exp (Complex.I * z * t) * (((legendre l).eval t : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((cos (z * t + 0) * (legendre l).eval t : ℝ) : ℂ) +
        Complex.I * ((cos (z * t + -(π / 2)) * (legendre l).eval t : ℝ) : ℂ) := by
    funext t
    rw [show Complex.I * (z : ℂ) * (t : ℂ) = ((z * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hc1 : Continuous fun t : ℝ ↦ ((cos (z * t + 0) * (legendre l).eval t : ℝ) : ℂ) := by
    fun_prop
  have hc2 : Continuous fun t : ℝ ↦
      Complex.I * ((cos (z * t + -(π / 2)) * (legendre l).eval t : ℝ) : ℂ) := by
    fun_prop
  rw [hfun, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_cos_mul_legendre, integral_cos_mul_legendre, zero_add,
    show -(π / 2) + (l : ℝ) * (π / 2) = l * (π / 2) - π / 2 by ring, cos_sub_pi_div_two,
    I_pow_eq_cos_add_sin]
  push_cast
  ring

/-! ### The derivatives of `j_l` and their bound -/

/-- **Every derivative of `j_l` as an integral.** For all `l`, `k` and all real `ψ`, `z`,
`∫_{-1}^{1} cos (z t + ψ + kπ/2) t^k P_l(t) dt = 2 cos (ψ + lπ/2) j_l⁽ᵏ⁾(z)`. Both sides of
`integral_cos_mul_legendre` are differentiated `k` times in `z`, the left side under the
integral sign. -/
theorem integral_cos_mul_pow_mul_legendre (l k : ℕ) (ψ z : ℝ) :
    ∫ t in (-1 : ℝ)..1, cos (z * t + (ψ + k * (π / 2))) * (t ^ k * (legendre l).eval t) =
      2 * cos (ψ + l * (π / 2)) * iteratedDeriv k (sphericalBesselJ l) z := by
  have h := congrFun (iteratedDeriv_integral_cos_mul (legendre l).continuous (-1) 1 ψ k) z
  have hfun : (fun z ↦ ∫ t in (-1 : ℝ)..1, cos (z * t + ψ) * (legendre l).eval t) =
      fun z ↦ 2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l z :=
    funext fun z ↦ integral_cos_mul_legendre l ψ z
  rw [hfun, iteratedDeriv_const_mul_field] at h
  exact h.symm

/-- For all `l`, `k` and all real `z`, `2 |j_l⁽ᵏ⁾(z)| ≤ ∫_{-1}^{1} |t|^k |P_l(t)| dt`. Multiplied
by `1/√(2π)` this is the first inequality after (7.3) of Hou, Wang and Yang (p. 69). It is
`integral_cos_mul_pow_mul_legendre` at the phase `-lπ/2`, with `|cos| ≤ 1`. -/
theorem two_mul_abs_iteratedDeriv_sphericalBesselJ_le (l k : ℕ) (z : ℝ) :
    2 * |iteratedDeriv k (sphericalBesselJ l) z| ≤
      ∫ t in (-1 : ℝ)..1, |t| ^ k * |(legendre l).eval t| := by
  have h := integral_cos_mul_pow_mul_legendre l k (-(l * (π / 2))) z
  rw [neg_add_cancel, cos_zero, mul_one] at h
  have hb : |2 * iteratedDeriv k (sphericalBesselJ l) z| ≤
      ∫ t in (-1 : ℝ)..1, |t ^ k * (legendre l).eval t| := by
    rw [← h]
    exact abs_integral_cos_mul_le (w := fun t : ℝ ↦ t ^ k * (legendre l).eval t) (by fun_prop)
      (by norm_num) (-(l * (π / 2)) + k * (π / 2)) z
  rw [abs_mul, abs_two] at hb
  simpa only [abs_mul, abs_pow] using hb

/-- If `x² ≤ (2/a) (2/b)` with `a, b > 0`, then `x ≤ 2 / √(a b)`. -/
private theorem le_two_div_sqrt_of_sq_le {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x ^ 2 ≤ 2 / a * (2 / b)) : x ≤ 2 / √(a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hab)]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ zero_le_two)
  rw [mul_pow, Real.sq_sqrt hab.le]
  calc x ^ 2 * (a * b) ≤ 2 / a * (2 / b) * (a * b) := mul_le_mul_of_nonneg_right h hab.le
    _ = 2 ^ 2 := by linear_combination 4 * (b * b⁻¹) * ha' + 4 * hb'

/-- For all `k` and `l`, `∫_{-1}^{1} |t|^k |P_l(t)| dt ≤ 2 / √((2k+1)(2l+1))`. Multiplied by
`1/√(2π)` this is the second inequality after (7.3) of Hou, Wang and Yang (p. 69). It is the
Cauchy-Schwarz inequality with `∫ t^(2k) = 2/(2k+1)` and `∫ P_l² = 2/(2l+1)`. -/
theorem integral_abs_pow_mul_abs_legendre_le (k l : ℕ) :
    ∫ t in (-1 : ℝ)..1, |t| ^ k * |(legendre l).eval t| ≤
      2 / √((2 * k + 1) * (2 * l + 1)) := by
  have h1 : ∫ t in (-1 : ℝ)..1, (|t| ^ k) ^ 2 = 2 / (2 * k + 1) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (integral_pow_two_mul_neg_one_one k)
    rw [← abs_pow, sq_abs, ← pow_mul']
  have h2 : ∫ t in (-1 : ℝ)..1, |(legendre l).eval t| ^ 2 = 2 / (2 * l + 1) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (integral_legendre_mul_self l)
    rw [sq_abs, sq]
  have hcs : (∫ t in (-1 : ℝ)..1, |t| ^ k * |(legendre l).eval t|) ^ 2 ≤
      2 / (2 * k + 1) * (2 / (2 * l + 1)) := by
    rw [← h1, ← h2]
    exact sq_integral_mul_le_integral_sq_mul_integral_sq (f := fun t : ℝ ↦ |t| ^ k)
      (g := fun t : ℝ ↦ |(legendre l).eval t|) (by norm_num) (by fun_prop) (by fun_prop)
  exact le_two_div_sqrt_of_sq_le (by positivity) (by positivity) hcs

/-- **The derivatives of the spherical Bessel functions.** For all `l`, `k` and all real `z`,
`|j_l⁽ᵏ⁾(z)| ≤ 1 / √((2k+1)(2l+1))`. This is the bound of Section 7.5 of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 69) for `j_l`. It controls every derivative of the radial factors of the
ball modes by a constant that decays in the order and in the degree. By the Legendre integral,
`2 j_l⁽ᵏ⁾(z)` is the integral of `cos (z t + (k - l) π/2) t^k P_l(t)`, and the Cauchy-Schwarz
inequality bounds `∫ |t|^k |P_l|`. -/
theorem abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt (l k : ℕ) (z : ℝ) :
    |iteratedDeriv k (sphericalBesselJ l) z| ≤ 1 / √((2 * k + 1) * (2 * l + 1)) := by
  have h := (two_mul_abs_iteratedDeriv_sphericalBesselJ_le l k z).trans
    (integral_abs_pow_mul_abs_legendre_le k l)
  calc |iteratedDeriv k (sphericalBesselJ l) z|
      = 2 * |iteratedDeriv k (sphericalBesselJ l) z| / 2 := by ring
    _ ≤ 2 / √((2 * k + 1) * (2 * l + 1)) / 2 := div_le_div_of_nonneg_right h zero_le_two
    _ = 1 / √((2 * k + 1) * (2 * l + 1)) := by ring

/-! ### The statements with `J_{l+1/2}`: (7.3) and the bound after it -/

/-- For every `l` and every `r > 0`, `J_{l+1/2}(r) / √r = √(2/π) j_l(r)`, with Mathlib's Bessel
function on the left. This is `besselJ_add_half` divided by `√r`. -/
theorem besselJ_add_half_div_sqrt (l : ℕ) {r : ℝ} (hr : 0 < r) :
    besselJ (l + 1 / 2) r / √r = √(2 / π) * sphericalBesselJ l r := by
  rw [div_eq_iff (Real.sqrt_pos.mpr hr).ne', besselJ_add_half l hr.le,
    show 2 * r / π = 2 / π * r by ring, Real.sqrt_mul (by positivity) r]
  ring

/-- **(7.3) of Hou, Wang and Yang** (arXiv:2509.25116v3, p. 69). For every `l` and every `r > 0`,
`J_{l+1/2}(r) / √r = (i^{-l} / √(2π)) ∫_{-1}^{1} e^{irt} P_l(t) dt`. The left side is real, and
the equation is stated in the complex numbers. It follows from `integral_exp_mul_legendre` and
`J_{l+1/2}(r) / √r = √(2/π) j_l(r)`, because `2/√(2π) = √(2/π)`. -/
theorem besselJ_add_half_div_sqrt_eq_integral (l : ℕ) {r : ℝ} (hr : 0 < r) :
    ((besselJ (l + 1 / 2) r / √r : ℝ) : ℂ) =
      Complex.I ^ (-(l : ℤ)) / (√(2 * π) : ℝ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) * (((legendre l).eval t : ℝ) : ℂ) := by
  have h4 : 2 / π * (2 * π) = 2 ^ 2 := by
    rw [show 2 / π * (2 * π) = 2 ^ 2 * (π / π) by ring, div_self Real.pi_ne_zero, mul_one]
  have hs : √(2 / π) * √(2 * π) = 2 := by
    rw [← Real.sqrt_mul (by positivity), h4, Real.sqrt_sq zero_le_two]
  have hs0 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : ((√(2 / π) : ℝ) : ℂ) = 2 / ((√(2 * π) : ℝ) : ℂ) := by
    rw [eq_div_iff hs0]
    exact_mod_cast hs
  have key : ∀ a s j : ℂ, a ≠ 0 → 2 / s * j = a⁻¹ / s * (2 * a * j) := fun a s j ha ↦ by
    rw [show a⁻¹ / s * (2 * a * j) = a⁻¹ * a * (2 / s * j) by ring, inv_mul_cancel₀ ha,
      one_mul]
  rw [integral_exp_mul_legendre, besselJ_add_half_div_sqrt l hr, zpow_neg, zpow_natCast,
    Complex.ofReal_mul, hc]
  exact key _ _ _ (pow_ne_zero l Complex.I_ne_zero)

/-- **The bound after (7.3), on the line.** For all `l`, `k` and all real `r`, the `k`-th
derivative of the smooth function `r ↦ √(2/π) j_l(r)` is at most `√2 / √(π (2k+1)(2l+1))` in
absolute value. For `r > 0` this function is `J_{l+1/2}(r) / √r`
(`besselJ_add_half_div_sqrt`). The bound is `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt`
times `√(2/π)`. -/
theorem abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le (l k : ℕ) (r : ℝ) :
    |iteratedDeriv k (fun r ↦ √(2 / π) * sphericalBesselJ l r) r| ≤
      √2 / √(π * ((2 * k + 1) * (2 * l + 1))) := by
  have hrw : √2 / √(π * ((2 * (k : ℝ) + 1) * (2 * l + 1))) =
      √(2 / π) * (1 / √((2 * (k : ℝ) + 1) * (2 * l + 1))) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div zero_le_two]
    ring
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hrw]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt l k r)
    (Real.sqrt_nonneg _)

/-- **The bound after (7.3) of Hou, Wang and Yang** (arXiv:2509.25116v3, p. 69). For all `l`,
`k` and every `r > 0`, the `k`-th derivative of `r ↦ J_{l+1/2}(r) / √r` at `r` is at most
`√2 / √(π (2k+1)(2l+1))` in absolute value. On `r > 0` the function is `√(2/π) j_l`, so its
derivatives there are those of `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le`. -/
theorem abs_iteratedDeriv_besselJ_add_half_div_sqrt_le (l k : ℕ) {r : ℝ} (hr : 0 < r) :
    |iteratedDeriv k (fun r ↦ besselJ (l + 1 / 2) r / √r) r| ≤
      √2 / √(π * ((2 * k + 1) * (2 * l + 1))) := by
  have h := Set.EqOn.iteratedDeriv_of_isOpen (f := fun r ↦ besselJ (l + 1 / 2) r / √r)
    (g := fun r ↦ √(2 / π) * sphericalBesselJ l r) (s := Ioi 0)
    (fun x hx ↦ besselJ_add_half_div_sqrt l hx) isOpen_Ioi k hr
  rw [h]
  exact abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le l k r

end PDE.Analysis.SpecialFunctions
