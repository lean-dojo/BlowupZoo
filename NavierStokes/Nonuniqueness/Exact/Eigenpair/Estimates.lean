/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Constants.Defs
public import PDE.Analysis.Variational.WeightedEnergyBall

/-!
# The scalar estimates of Section 4.4 of Hou, Wang and Yang

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, pp. 39-41: the
bounds (4.51), (4.53), (4.61) of the linear eigenvalue functional, the coercivity (4.55) with
the coefficients (4.56), the a priori estimate (4.62) and the invariance of the ball (4.60)
under Assumption 7.

## Motivation

The eigenpair map of Proposition 2 is controlled by a handful of norms of the unknown and of
the data. Once each term of the bilinear form is bounded, which inequalities between real
numbers close the argument?

## The idea

Write `x = ‖v₁‖₂`, `y = ‖∇v₁‖₂` and `N = (η_v x² + y²)^{1/2}` for the weighted energy norm.

* The functional `λ_lin((I + G^v) v₁) = ⟨v₁, g₀ + g_U⟩` splits in two. The part `⟨g₀, v₁⟩` is
  `⟨∇w, ∇v₁⟩ + ⟨E, v₁⟩` after an auxiliary solve, so it is at most `M₅ N` by a weighted
  Cauchy–Schwarz inequality (4.51). The part `⟨g_U, v₁⟩` is at most `ε₅ x ≤ ε₅ N / √η_v`. Their
  sum gives (4.53), and (4.61) on the ball `N ≤ R_v`.
* The four contributions to the bilinear form add up to
  `a x² + b y² - c x y - Θ_s |λ_lin| x²` with the coefficients (4.56). This is (4.55).
* On the ball `|λ_lin| ≤ (M₅ + ε₅ / √η_v) R_v`, so the mass coefficient becomes `ã`, and the
  forcing bound gives (4.62): `ã x² + b y² - c x y ≤ ε̂ x`.
* Under (4.59), (4.62) gives `N² ≤ ε̂² / (4 (ã - η_v b) (b - c / (2 √η_v))) < R_v²`.

## Main results

All statements are about real numbers and hold for all values with the stated signs (scope:
all).

* `mul_add_mul_le_sqrt_mul_sqrt`, `abs_le_mul_sqrt_of_weight_le`: the weighted Cauchy–Schwarz bound,
  and its monotonicity in the mass weight (p. 46).
* `abs_add_le_mul_sqrt`, `abs_le_mul_radius`: the bounds of the eigenvalue functional.
* `quadratic_le_form`: the coercivity with the coefficients `Coefficients` of (4.56).
* `aTilde_quadratic_constraint`: the a priori estimate.
* `EigenpairBoundedMapping.energy_le`, `EigenpairBoundedMapping.energy_lt`: the bound of the output
  and the invariance of the ball.

## Relations

`EigenpairBoundedMapping.energy_le` and `EigenpairBoundedMapping.energy_lt` are
`PDE.Analysis.Variational.weighted_energy_le_of_quadratic_constraint` and
`weighted_energy_lt_of_capacity` with the names of `Constants/Defs.lean`. The existence theorem
that uses these inequalities is
`NavierStokes.Nonuniqueness.exists_tendsto_weak_of_ball_scalar_feedback`.

## What stays open

Nothing here: these are statements about real numbers. The bounds of the individual terms
for fields are in `Eigenpair/Coercivity.lean` ((4.52), (4.54) and the two estimates after it,
from Lemmas 6 and 7) and `Eigenpair/Bounds.lean` ((4.53), (4.58)).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair

open Real

set_option linter.missingDocs true

/-- **(4.51)**, p. 39, the weighted Cauchy–Schwarz inequality: with `A = ‖∇w‖₂`, `B = ‖E‖₂`,
`x = ‖v₁‖₂` and `y = ‖∇v₁‖₂`,

`A y + B x ≤ (A² + B² / η)^{1/2} (η x² + y²)^{1/2}`.

The right side is `M₅ ‖v₁‖_{H¹,η}`. -/
theorem mul_add_mul_le_sqrt_mul_sqrt {η A B x y : ℝ} (hη : 0 < η) :
    A * y + B * x ≤ √(A ^ 2 + B ^ 2 / η) * √(η * x ^ 2 + y ^ 2) := by
  have h1 : 0 ≤ A ^ 2 + B ^ 2 / η := by positivity
  have h2 : 0 ≤ η * x ^ 2 + y ^ 2 := by positivity
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, sq_sqrt h1, sq_sqrt h2]
  have hid : (A ^ 2 + B ^ 2 / η) * (η * x ^ 2 + y ^ 2) - (A * y + B * x) ^ 2 =
      (η * A * x - B * y) ^ 2 / η := by
    field_simp
    ring
  have : 0 ≤ (η * A * x - B * y) ^ 2 / η := by positivity
  linarith

/-- **The dual bound (4.51) in a larger mass weight**, p. 46: "the weighted dual norm decreases
when the mass weight increases". A bound by `M₅ ‖v₁‖_{H¹,η}` holds with every `η' ≥ η`. -/
theorem abs_le_mul_sqrt_of_weight_le {η η' M₅ P x y : ℝ} (hηη : η ≤ η') (hM₅ : 0 ≤ M₅)
    (h : |P| ≤ M₅ * √(η * x ^ 2 + y ^ 2)) : |P| ≤ M₅ * √(η' * x ^ 2 + y ^ 2) :=
  h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [sq_nonneg x])) hM₅)

/-- **(4.53)**, p. 39: if `|⟨g₀, v₁⟩| ≤ M₅ ‖v₁‖_{H¹,η}` (4.51) and `|⟨g_U, v₁⟩| ≤ ε₅ ‖v₁‖₂`
(4.52), then `|λ_lin((I + G^v) v₁)| ≤ (M₅ + ε₅ / √η) ‖v₁‖_{H¹,η}`. -/
theorem abs_add_le_mul_sqrt {η M₅ ε₅ P₀ PU x y : ℝ} (hη : 0 < η) (hε₅ : 0 ≤ ε₅)
    (h451 : |P₀| ≤ M₅ * √(η * x ^ 2 + y ^ 2)) (h452 : |PU| ≤ ε₅ * x) :
    |P₀ + PU| ≤ (M₅ + ε₅ / √η) * √(η * x ^ 2 + y ^ 2) := by
  have hsη : 0 < √η := sqrt_pos.mpr hη
  have hxn : x ≤ √(η * x ^ 2 + y ^ 2) / √η := by
    rw [le_div_iff₀ hsη]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt hη.le]
    nlinarith [sq_nonneg y]
  calc
    |P₀ + PU| ≤ |P₀| + |PU| := abs_add_le _ _
    _ ≤ M₅ * √(η * x ^ 2 + y ^ 2) + ε₅ * (√(η * x ^ 2 + y ^ 2) / √η) :=
      add_le_add h451 (h452.trans (mul_le_mul_of_nonneg_left hxn hε₅))
    _ = (M₅ + ε₅ / √η) * √(η * x ^ 2 + y ^ 2) := by ring

/-- **(4.61)**, p. 41: on the ball `‖v₁‖_{H¹,η} ≤ R`, (4.53) gives
`|λ_lin((I + G^v) v₁)| ≤ (M₅ + ε₅ / √η) R`. -/
theorem abs_le_mul_radius {η R M₅ ε₅ P x y : ℝ} (hη : 0 < η) (hR : 0 ≤ R) (hM₅ : 0 ≤ M₅)
    (hε₅ : 0 ≤ ε₅) (h453 : |P| ≤ (M₅ + ε₅ / √η) * √(η * x ^ 2 + y ^ 2))
    (hball : η * x ^ 2 + y ^ 2 ≤ R ^ 2) : |P| ≤ (M₅ + ε₅ / √η) * R := by
  have hsη : 0 < √η := sqrt_pos.mpr hη
  refine h453.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sqrt_le_iff.mpr ⟨hR, hball⟩

/-- **(4.55)**, p. 40, without the feedback term: with the coefficients (4.56), the four
contributions to the bilinear form add up to at least `a x² + b y² - c x y`. Here
`T₁ = ⟨(L₀ - L_ap^v) v₁, v₁⟩`, bounded below by Lemma 3; `T₂ = ⟨(U·∇)v₁ + (v₁·∇)U, v₁⟩`, bounded
by (4.54) with `g = ‖∇U‖₂`; `T₃ = ⟨(U·∇)v₂ + (v₂·∇)U, v₁⟩`; and `T₄ = λ_con ⟨v₁ + v₂, v₁⟩` with
`|λ_con| ≤ lcon`. -/
theorem quadratic_le_form {K₄ η₁ lam M₁ M₂ g Θs lcon Θφ Θdφ a b c T₁ T₂ T₃ T₄ x y : ℝ}
    (hco : Coefficients K₄ η₁ lam M₁ M₂ g Θs lcon Θφ Θdφ a b c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : (1 / 4 - η₁ - lam - M₂) * x ^ 2 + (1 - M₁) * y ^ 2 ≤ T₁)
    (h₂ : |T₂| ≤ g / (2 * π * √3) * (x ^ 2 + y ^ 2))
    (h₃ : |T₃| ≤ 2 / √3 * K₄ * g * √(Θφ * Θdφ) * x * y)
    (h₄ : |T₄| ≤ Θs * lcon * x ^ 2) :
    a * x ^ 2 + b * y ^ 2 - c * x * y ≤ T₁ + T₂ + T₃ - T₄ := by
  have ha := mul_le_mul_of_nonneg_right hco.a_le (sq_nonneg x)
  have hb := mul_le_mul_of_nonneg_right hco.b_le (sq_nonneg y)
  have hc := mul_le_mul_of_nonneg_right hco.le_c (mul_nonneg hx hy)
  have e₂ := neg_abs_le T₂
  have e₃ := neg_abs_le T₃
  have e₄ := le_abs_self T₄
  nlinarith

/-- **(4.62)**, p. 41: on the input ball the feedback `|λ_lin| ≤ (M₅ + ε₅ / √η) R` lowers the
mass coefficient to `ã`. If the form with the frozen scalar `s` is `T - s·K` with
`a x² + b y² - c x y ≤ T` (4.55), `|K| ≤ Θ_s x²`, and the output satisfies
`T - s·K ≤ ε̂ x` (the equation tested with the output, and (4.58)), then
`ã x² + b y² - c x y ≤ ε̂ x`. -/
theorem aTilde_quadratic_constraint {η R a b c Θs M₅ ε₅ εhat s T K x y : ℝ}
    (h455 : a * x ^ 2 + b * y ^ 2 - c * x * y ≤ T) (hK : |K| ≤ Θs * x ^ 2)
    (h461 : |s| ≤ (M₅ + ε₅ / √η) * R) (htest : T - s * K ≤ εhat * x) :
    aTilde a Θs M₅ ε₅ η R * x ^ 2 + b * y ^ 2 - c * x * y ≤ εhat * x := by
  have hsK : |s * K| ≤ (M₅ + ε₅ / √η) * R * (Θs * x ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul h461 hK (abs_nonneg _) ((abs_nonneg _).trans h461)
  have := le_abs_self (s * K)
  unfold aTilde
  nlinarith

namespace EigenpairBoundedMapping

variable {η R a b c Θs M₅ ε₅ εhat x y : ℝ}

/-- **The bound of the output** (p. 41, the display after (4.62)): under Assumption 7, (4.62)
gives `‖v₁*‖²_{H¹,η} ≤ ε̂² / (4 (ã - η b) (b - c / (2 √η)))`. -/
theorem energy_le (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c)
    (h462 : aTilde a Θs M₅ ε₅ η R * x ^ 2 + b * y ^ 2 - c * x * y ≤ εhat * x) :
    η * x ^ 2 + y ^ 2 ≤
      εhat ^ 2 / (4 * (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η))) :=
  PDE.Analysis.Variational.weighted_energy_le_of_quadratic_constraint h.η_pos hc h.lt_b
    h.lt_aTilde h462

/-- **The invariance of the ball (4.60)** (p. 41): "By (4.59), `‖v₁*‖_{H¹,η} < R`; thus
`T_R^v(B_R^v) ⊂ B_R^v`". -/
theorem energy_lt (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c)
    (h462 : aTilde a Θs M₅ ε₅ η R * x ^ 2 + b * y ^ 2 - c * x * y ≤ εhat * x) :
    η * x ^ 2 + y ^ 2 < R ^ 2 :=
  PDE.Analysis.Variational.weighted_energy_lt_of_capacity h.η_pos h.R_pos hc h.lt_b h.capacity
    h462

end EigenpairBoundedMapping

end NavierStokes.Nonuniqueness.Exact.Eigenpair
