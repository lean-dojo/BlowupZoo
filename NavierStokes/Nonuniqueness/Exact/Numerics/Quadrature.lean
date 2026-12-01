/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Upstream.SymLean.Continuum.Quadrature.TensorComposite

/-!
# Section 7.2 of Hou, Wang and Yang: quadrature and its error

## Motivation

Section 7.2 of arXiv:2509.25116v3 (p. 66) integrates the fields that involve the compensation
matrix `Q` with the composite seven-point Newton-Cotes rule and prints three error estimates. Are
the printed estimates theorems, with the printed constants?

## The idea

The one-dimensional display is the remainder of the seven-point rule, `-(9/1400) h⁹ f⁽⁸⁾(ξ)`. It
comes from Peano's kernel, which is negative inside the panel. Adding the panels gives
`(3/2800) L h⁸ ‖f⁽⁸⁾‖` on an interval of length `L`. On the square `[0,π/2]²` the rule in each
direction gives `(3/2800) (π/2)² = 3π²/11200` times the sum of the two pure eighth derivatives,
each with its own step. For a product of fields the eighth derivative is bounded by Leibniz's
rule. Where the integrand vanishes outside the support of `Q`, the integral is the integral over
the support.

## Main results

Every statement is for all functions with the stated smoothness; none is about the data.

* `newtonCotesSeven` (all `f` of class `C⁸`): the first display of Section 7.2,
  `∫ₐᵇ f = (h/140)(41 f(x₀) + … + 41 f(x₆)) - (9/1400) h⁹ f⁽⁸⁾(ξ)`, `ξ ∈ (a,b)`.
* `quad`, `quad_error` (all `f`): the second display,
  `|∫∫ f - Quad(f)| ≤ (3π²/11200)(‖∂β⁸ f‖ hβ⁸ + ‖∂θ⁸ f‖ hθ⁸)` on `[0,π/2]²`.
* `quad_error_inner` (all `f`, `g`): the third display, for the integrand `f g sin θ`.
* `leibniz_bound`, `leibniz_bound_of_le` (all finite products, all orders `n`): the fourth
  display, the bound of `∂ⁿ(f₁ ⋯ f_m)` by the multinomial sum. The paper prints `n = 8`.
* `integral_eq_integral_support` (all integrands): the sentence "quadrature is performed
  separately on its support".

## Relations

`newtonCotesSeven` is `CAS.Continuum.newtonCotesSevenRule.exists_integral_eq` for a function that
is smooth on the line. `quad_error` is
`CAS.Continuum.newtonCotesSevenRule.abs_integral_integral_sub_tensor_le` on `[0,π/2]²`, and
`quad_error_inner` is `quad_error` for the product. `leibniz_bound` is Mathlib's
`norm_iteratedFDeriv_prod_le` in one variable. The authors' note `matrix_func.md` proves the same
constants (`-9/1400`, `3/2800`).

## What stays open

The fields of the paper are smooth on the whole line, so the statements here use `iteratedDeriv`
and `ContDiff`. The versions for functions that are smooth on the interval only are the ones in
`Upstream/SymLean`. The derivative bounds `Dβ`, `Dθ` are hypotheses here; Section 7.3 and
Section 7.5 supply them.
-/

@[expose] public section

open CAS.Continuum MeasureTheory Set Real

namespace NavierStokes.Nonuniqueness.Exact.Numerics

/-- **The seven-point rule with its remainder** (v3, Section 7.2, p. 66, first display). For `f`
of class `C⁸`, `a < b`, `h = (b-a)/6` and `xᵢ = a + i h`, there is `ξ` in `(a,b)` with
`∫ₐᵇ f = (h/140)(41 f(x₀) + 216 f(x₁) + 27 f(x₂) + 272 f(x₃) + 27 f(x₄) + 216 f(x₅) + 41 f(x₆))
- (9/1400) h⁹ f⁽⁸⁾(ξ)`. This is the mean value form of Peano's remainder for the rule, whose
kernel is negative inside the panel. -/
theorem newtonCotesSeven {f : ℝ → ℝ} {a b h : ℝ} (hab : a < b) (hh : h = (b - a) / 6)
    (hf : ContDiff ℝ 8 f) :
    ∃ ξ ∈ Ioo a b, ∫ x in a..b, f x =
      h / 140 * (41 * f a + 216 * f (a + h) + 27 * f (a + 2 * h) + 272 * f (a + 3 * h) +
        27 * f (a + 4 * h) + 216 * f (a + 5 * h) + 41 * f (a + 6 * h)) -
      9 / 1400 * h ^ 9 * iteratedDeriv 8 f ξ := by
  subst hh
  obtain ⟨ξ, hξ, h⟩ := newtonCotesSevenRule.exists_integral_eq hab hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  rw [h, newtonCotesSevenRule.valueOn_eq_formula, iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hab) hf.contDiffAt (Ioo_subset_Icc_self hξ),
    show a + 6 * ((b - a) / 6) = b by ring]

/-- `Quad(f)` of Section 7.2: the composite seven-point rule in each direction on `[0,π/2]²`,
with `Nβ` panels in `β` and `Nθ` panels in `θ`, that is `6 Nβ` and `6 Nθ` subintervals. -/
noncomputable def quad (f : ℝ → ℝ → ℝ) (Nβ Nθ : ℕ) : ℝ :=
  uniformCompositeValue newtonCotesSevenRule
    (fun β ↦ uniformCompositeValue newtonCotesSevenRule (f β) Nθ 0 (π / 2)) Nβ 0 (π / 2)

/-- **The error of `Quad` on the square** (v3, Section 7.2, p. 66, second display). Let `f` be
continuous on the plane and of class `C⁸` in each variable, with `|∂β⁸ f| ≤ Dβ` and
`|∂θ⁸ f| ≤ Dθ` on `[0,π/2]²`. With the steps `hβ = (π/2)/(6 Nβ)` and `hθ = (π/2)/(6 Nθ)`,
`|∫₀^{π/2} ∫₀^{π/2} f dθ dβ - Quad(f)| ≤ (3π²/11200)(Dβ hβ⁸ + Dθ hθ⁸)`. Each direction
contributes its one-dimensional error `(3/2800)(π/2) h⁸ D`, and the other direction a factor
`π/2`. No mixed derivative enters. -/
theorem quad_error {f : ℝ → ℝ → ℝ} {Nβ Nθ : ℕ} {hβ hθ Dβ Dθ : ℝ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hhβ : hβ = π / 2 / (6 * Nβ)) (hhθ : hθ = π / 2 / (6 * Nθ))
    (hcont : Continuous (Function.uncurry f))
    (hfβ : ∀ θ, ContDiff ℝ 8 fun β ↦ f β θ) (hfθ : ∀ β, ContDiff ℝ 8 (f β))
    (hDβ : ∀ β ∈ Icc 0 (π / 2), ∀ θ ∈ Icc 0 (π / 2), |iteratedDeriv 8 (fun β ↦ f β θ) β| ≤ Dβ)
    (hDθ : ∀ β ∈ Icc 0 (π / 2), ∀ θ ∈ Icc 0 (π / 2), |iteratedDeriv 8 (f β) θ| ≤ Dθ) :
    |(∫ β in 0..π / 2, ∫ θ in 0..π / 2, f β θ) - quad f Nβ Nθ| ≤
      3 * π ^ 2 / 11200 * (Dβ * hβ ^ 8 + Dθ * hθ ^ 8) := by
  have hpi : (0 : ℝ) < π / 2 := by positivity
  unfold quad
  refine (newtonCotesSevenRule.abs_integral_integral_sub_tensor_le (F := f) (a := 0)
    (b := π / 2) (c := 0) (d := π / 2) (Cx := Dβ) (Cy := Dθ) hpi hpi hNβ hNθ
    (fun θ _ ↦ (hfβ θ).contDiffOn) (fun β _ ↦ (hfθ β).contDiffOn)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0
      (π / 2)).intervalIntegrable _ _) (fun θ hθ' β hβ' ↦ ?_) (fun β hβ' θ hθ' ↦ ?_)).trans_eq ?_
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hpi) (hfβ θ).contDiffAt hβ',
      Real.norm_eq_abs]
    exact hDβ β hβ' θ hθ'
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hpi) (hfθ β).contDiffAt hθ',
      Real.norm_eq_abs]
    exact hDθ β hβ' θ hθ'
  · subst hhβ hhθ
    ring

/-- **The error of `Quad` for an inner product** (v3, Section 7.2, p. 66, third display). For
the integrand `f g sin θ` of an `L²` inner product, with `Fβ` a bound of `|∂β⁸(f g)|` and `Fθ` a
bound of `|∂θ⁸(f g sin θ)|` on `[0,π/2]²`,
`|∫∫ f g sin θ - Quad(f g sin θ)| ≤ (3π²/11200)(Fβ hβ⁸ + Fθ hθ⁸)`. The factor `sin θ` does not
depend on `β` and is at most `1`, so `Fβ` bounds the `β` derivative of the integrand. -/
theorem quad_error_inner {f g : ℝ → ℝ → ℝ} {Nβ Nθ : ℕ} {hβ hθ Fβ Fθ : ℝ} (hNβ : 0 < Nβ)
    (hNθ : 0 < Nθ) (hhβ : hβ = π / 2 / (6 * Nβ)) (hhθ : hθ = π / 2 / (6 * Nθ))
    (hcont : Continuous (Function.uncurry fun β θ ↦ f β θ * g β θ * sin θ))
    (hfβ : ∀ θ, ContDiff ℝ 8 fun β ↦ f β θ * g β θ)
    (hfθ : ∀ β, ContDiff ℝ 8 fun θ ↦ f β θ * g β θ * sin θ)
    (hFβ : ∀ β ∈ Icc 0 (π / 2), ∀ θ ∈ Icc 0 (π / 2),
      |iteratedDeriv 8 (fun β ↦ f β θ * g β θ) β| ≤ Fβ)
    (hFθ : ∀ β ∈ Icc 0 (π / 2), ∀ θ ∈ Icc 0 (π / 2),
      |iteratedDeriv 8 (fun θ ↦ f β θ * g β θ * sin θ) θ| ≤ Fθ) :
    |(∫ β in 0..π / 2, ∫ θ in 0..π / 2, f β θ * g β θ * sin θ) -
        quad (fun β θ ↦ f β θ * g β θ * sin θ) Nβ Nθ| ≤
      3 * π ^ 2 / 11200 * (Fβ * hβ ^ 8 + Fθ * hθ ^ 8) := by
  refine quad_error hNβ hNθ hhβ hhθ hcont (fun θ ↦ (hfβ θ).mul contDiff_const) hfθ
    (fun β hβ' θ hθ' ↦ ?_) hFθ
  rw [iteratedDeriv_mul_const_field, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)).trans (hFβ β hβ' θ hθ')

/-- **Leibniz's bound for a product** (v3, Section 7.2, p. 66, fourth display). For functions
`f j`, `j ∈ u`, of class `Cⁿ` on the line, the `n`-th derivative of their product at `x` is at
most the sum, over the ways `p` to distribute `n` derivatives among the factors, of the
multinomial coefficient of `p` times the product of the sizes of the derivatives of the factors.
The paper prints the case `n = 8`. This is Mathlib's `norm_iteratedFDeriv_prod_le` in one
variable. -/
theorem leibniz_bound {ι : Type*} [DecidableEq ι] {u : Finset ι} {f : ι → ℝ → ℝ} {n : ℕ}
    (hf : ∀ j ∈ u, ContDiff ℝ n (f j)) (x : ℝ) :
    |iteratedDeriv n (fun t ↦ ∏ j ∈ u, f j t) x| ≤
      ∑ p ∈ u.sym n, ((p : Multiset ι).countPerms : ℝ) *
        ∏ j ∈ u, |iteratedDeriv ((p : Multiset ι).count j) (f j) x| := by
  have h := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) hf (x := x) (n := n) le_rfl
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using h

/-- **Leibniz's bound from bounds of the factors**, the form `F_t(f₁, …, f_m)` of Section 7.2:
if `|∂ⁱ f_j(x)| ≤ B j i` for every factor `j` and every order `i ≤ n`, then
`|∂ⁿ(f₁ ⋯ f_m)(x)| ≤ ∑_p (n; p) ∏_j B j (p_j)`. -/
theorem leibniz_bound_of_le {ι : Type*} [DecidableEq ι] {u : Finset ι} {f : ι → ℝ → ℝ} {n : ℕ}
    (hf : ∀ j ∈ u, ContDiff ℝ n (f j)) {x : ℝ} {B : ι → ℕ → ℝ}
    (hB : ∀ j ∈ u, ∀ i ≤ n, |iteratedDeriv i (f j) x| ≤ B j i) :
    |iteratedDeriv n (fun t ↦ ∏ j ∈ u, f j t) x| ≤
      ∑ p ∈ u.sym n, ((p : Multiset ι).countPerms : ℝ) *
        ∏ j ∈ u, B j ((p : Multiset ι).count j) := by
  refine (leibniz_bound hf x).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j hj ↦ ?_) (Nat.cast_nonneg _)
  exact hB j hj _ ((Multiset.count_le_card j _).trans_eq p.2)

/-- **Quadrature on the support** (v3, Section 7.2, p. 66: "For integrands involving `Q`,
quadrature is performed separately on its support, so that no quadrature cell crosses the support
boundary"). If the integrand vanishes on `[s, b]`, its integral over `[a, b]` is the integral over
`[a, s]`, to which the rule and its remainder apply with derivatives taken on `[a, s]` alone. -/
theorem integral_eq_integral_support {f : ℝ → ℝ} {a s b : ℝ} (hsb : s ≤ b)
    (hf : IntervalIntegrable f volume a s) (hzero : ∀ x ∈ Icc s b, f x = 0) :
    ∫ x in a..b, f x = ∫ x in a..s, f x := by
  have hzero' : ∫ x in s..b, f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := b)]
    exact intervalIntegral.integral_congr fun x hx ↦ hzero x (by rwa [uIcc_of_le hsb] at hx)
  have hint : IntervalIntegrable f volume s b :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun x hx ↦
      (hzero x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hsb] at hx))).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hf hint, hzero', add_zero]

end NavierStokes.Nonuniqueness.Exact.Numerics
