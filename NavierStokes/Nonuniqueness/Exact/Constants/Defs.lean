/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The constants of Section 4 of Hou, Wang and Yang as functions of their inputs

## Motivation

Sections 4.2 to 4.4 of arXiv:2509.25116v3 turn a handful of certified numbers into the constants
`M₁`, `M₂`, `M₃`, `M₄`, `R_U`, `c^U`, `J` and `ã^v`, and into the two conditions, Assumptions 6
and 7, under which the fixed-point maps of Propositions 1 and 2 send a ball to itself. Which
formulas are these, and what do they satisfy for all values of their inputs?

## The idea

Each constant is a formula in real numbers, so we define it once as a function on `ℝ`, with no
field, operator or norm in sight. The analysis of Section 4 proves estimates with these formulas
as their constants, and Section 4.5 evaluates the same formulas at the certified numbers. Both
sides then talk about one definition.

Three facts hold for all inputs and are proved here. The formulas are monotone in the directions
in which Section 4.5 rounds, which is what lets a certified upper bound of an input stand in for
the input. The radius `R_U` of (4.35) is a root of the quadratic `ε + (M₃ / η) R² = b √η R` that
makes the profile ball invariant, and it is the smaller root: every radius that satisfies the
inequality is at least `R_U`. Assumption 7 gives `ã > 0`, `b > 0` and `c² < 4 ã b`, as the paper
says after (4.59).

## Main results

All of these hold for all real inputs with the stated signs (scope: all).

* `M1`, `M2` ((4.20), p. 33), `M3` ((4.33), p. 35), `M4` ((4.34)), `RU` ((4.35), p. 36), `cLower`
  (the right side of (4.41), p. 37), `J` ((4.43), p. 37), `aTilde` (Assumption 7, p. 41): the
  formulas.
* `ProfileBoundedMapping` (p. 35), `Coefficients` ((4.56), p. 40), `EigenpairBoundedMapping`
  ((4.59), p. 41): the conditions, as propositions about real numbers.
* `M1_le_M1`, `M2_le_M2`, `M3_le_M3`, `cLower_le_cLower`, `J_le_J`: monotonicity.
* `RU_root`: `ε + (M₃ / η) R_U² = b √η R_U` with `η = a / b`, when `M₄ ≥ 0`.
* `RU_le_of_invariant`: a radius `R` with `ε + (M₃ / η) R² ≤ b √η R` has `R_U ≤ R`.
* `EigenpairBoundedMapping.b_pos`, `EigenpairBoundedMapping.aTilde_pos`,
  `EigenpairBoundedMapping.sq_lt`: the consequences of (4.59).

## Relations

`Profile.lean` and `Eigenpair.lean` of this folder evaluate these formulas at the numbers of
Section 4.5.1 and prove (4.88) to (4.110). The existing proof of level 8 has its own constants in
`NavierStokes/Nonuniqueness/Profile/FrozenParameters.lean`, with `M₁ = K₅ + K₆ / (1 - ε₄²)` and a
two-radius box in place of the weighted ball; nothing here changes them. The constant `K₄` of
Lemma 6 enters `cLower` and `Coefficients` as a variable, so these formulas do not depend on how
Appendix A states it.

## What stays open

That the estimate (4.42) gives `p x + q y ≤ J` for the two norms `x`, `y` of the correction, and
that Assumption 7 makes the eigenpair ball invariant, belong to the analysis of Sections 4.3 and
4.4 and are not proved in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open Real

/-! ## The formulas -/

/-- The gradient constant `M₁ = K₅ + K₆ / (1 - ε₄)²` of Lemma 3 ((4.20), p. 33), from the tail
constant `K₅`, the constant `K₆` on the complement of the retained modes and the angle `ε₄`. -/
noncomputable def M1 (K₅ K₆ ε₄ : ℝ) : ℝ := K₅ + K₆ / (1 - ε₄) ^ 2

/-- The mass constant `M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖_∞ + Θ_r` of Lemma 3 ((4.20), p. 33). -/
noncomputable def M2 (η₂ M₁ ε₃ lamQ Θr : ℝ) : ℝ := η₂ * M₁ + ε₃ * lamQ + Θr

/-- The nonlinear constant `M₃ = √Θ_Q G + Θ_Q I` of (4.33), p. 35, where `G` is the root of
`∑ⱼ ‖∇φⱼ‖²_∞` and `I` the root of `∑ᵢⱼ ‖φᵢ · ∇φⱼ‖²`. -/
noncomputable def M3 (ΘQ G I : ℝ) : ℝ := √ΘQ * G + ΘQ * I

/-- The discriminant `M₄ = a² - 4 M₃ ε` of Assumption 6 ((4.34), p. 35). -/
noncomputable def M4 (a M₃ ε : ℝ) : ℝ := a ^ 2 - 4 * M₃ * ε

/-- The radius `R_U = 2 √η ε / (a + √M₄)` of the profile ball, with `η = a / b` ((4.35),
p. 36). -/
noncomputable def RU (a b M₃ ε : ℝ) : ℝ := 2 * √(a / b) * ε / (a + √(M4 a M₃ ε))

/-- The right side of (4.41), p. 37: the mixed coefficient `c^U` of the refined estimate (4.42)
may be any number at least `K₄ R / √(3 η) (√Θ_φ Θ_∇φ^{3/2} + η^{1/4} / √2 Θ_∇φ)`. -/
noncomputable def cLower (K₄ R η Θφ Θdφ : ℝ) : ℝ :=
  K₄ * R / √(3 * η) * (√Θφ * Θdφ ^ (3 / 2 : ℝ) + η ^ (1 / 4 : ℝ) / √2 * Θdφ)

/-- The joint bound `J(a, b, c, ε; p, q)` of (4.43), p. 37: the largest value of `p x + q y` on
the ellipse `a x² + b y² - c x y ≤ ε x`. -/
noncomputable def J (a b c ε p q : ℝ) : ℝ :=
  2 * ε / (4 * a * b - c ^ 2) * (b * p + c * q / 2 + √(b * (b * p ^ 2 + c * p * q + a * q ^ 2)))

/-- The mass coefficient `ã = a - Θ_s (M₅ + ε₅ / √η) R` of Assumption 7 (p. 41): what is left of
`a` after the feedback of the eigenvalue on the ball of radius `R`. -/
noncomputable def aTilde (a Θs M₅ ε₅ η R : ℝ) : ℝ := a - Θs * (M₅ + ε₅ / √η) * R

/-! ## The conditions -/

/-- Assumption 6 of the paper (p. 35), for real numbers: the coefficients `a`, `b` are positive
with `a ≤ 1/4 - η₁ - M₂` and `b ≤ 1 - M₁`, and `M₄ = a² - 4 M₃ ε > 0` ((4.34)). -/
structure ProfileBoundedMapping (η₁ M₁ M₂ M₃ ε a b : ℝ) : Prop where
  /-- The mass coefficient is positive. -/
  a_pos : 0 < a
  /-- The gradient coefficient is positive. -/
  b_pos : 0 < b
  /-- `a ≤ 1/4 - η₁ - M₂`. -/
  a_le : a ≤ 1 / 4 - η₁ - M₂
  /-- `b ≤ 1 - M₁`. -/
  b_le : b ≤ 1 - M₁
  /-- (4.34): `M₄ > 0`. -/
  M4_pos : 0 < M4 a M₃ ε

/-- The choice (4.56) of the coefficients of the eigenpair form (p. 40), for real numbers: with
`g` in the place of `‖∇U‖₂` and `lcon` in the place of `|λ_con|`,
`a ≤ 1/4 - η₁ - λ̄ - M₂ - g / (2π√3) - Θ_s lcon`, `b ≤ 1 - M₁ - g / (2π√3)` and
`c ≥ (2/√3) K₄ g √(Θ_φ Θ_∇φ)`. -/
structure Coefficients (K₄ η₁ lam M₁ M₂ g Θs lcon Θφ Θdφ a b c : ℝ) : Prop where
  /-- The mass coefficient of (4.56). -/
  a_le : a ≤ 1 / 4 - η₁ - lam - M₂ - g / (2 * π * √3) - Θs * lcon
  /-- The gradient coefficient of (4.56). -/
  b_le : b ≤ 1 - M₁ - g / (2 * π * √3)
  /-- The mixed coefficient of (4.56). -/
  le_c : 2 / √3 * K₄ * g * √(Θφ * Θdφ) ≤ c

/-- Assumption 7 of the paper (p. 41), for real numbers: a weight `η > 0`, a radius `R > 0` and
the two inequalities of (4.59), `b > c / (2√η)` and
`(ã - η b) (b - c / (2√η)) > ε̂² / (4 R²)`, with `ã = aTilde a Θs M₅ ε₅ η R`. The coefficients
`a`, `b`, `c` are those of `Coefficients`. -/
structure EigenpairBoundedMapping (η R a b c Θs M₅ ε₅ εhat : ℝ) : Prop where
  /-- The weight of the energy norm is positive. -/
  η_pos : 0 < η
  /-- The radius of the ball is positive. -/
  R_pos : 0 < R
  /-- The first inequality of (4.59). -/
  lt_b : c / (2 * √η) < b
  /-- The second inequality of (4.59). -/
  capacity : εhat ^ 2 / (4 * R ^ 2) < (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η))

/-! ## Monotonicity -/

/-- `M₁` grows with `K₅`, with `K₆` and with `ε₄ < 1`. -/
theorem M1_le_M1 {K₅ K₅' K₆ K₆' ε₄ ε₄' : ℝ} (h₅ : K₅ ≤ K₅') (h₆ : K₆ ≤ K₆') (h₆' : 0 ≤ K₆')
    (hε : ε₄ ≤ ε₄') (hε' : ε₄' < 1) : M1 K₅ K₆ ε₄ ≤ M1 K₅' K₆' ε₄' := by
  have h1 : 0 < 1 - ε₄' := by linarith
  have h2 : (1 - ε₄') ^ 2 ≤ (1 - ε₄) ^ 2 := pow_le_pow_left₀ h1.le (by linarith) 2
  exact add_le_add h₅ ((div_le_div_of_nonneg_right h₆ (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left h₆' (pow_pos h1 2) h2))

/-- `M₂` grows with `M₁`, `ε₃`, `‖λ_max(Q)‖_∞ ≥ 0` and `Θ_r`, for a weight `η₂ ≥ 0`. -/
theorem M2_le_M2 {η₂ M₁ M₁' ε₃ ε₃' lamQ lamQ' Θr Θr' : ℝ} (hη : 0 ≤ η₂) (hM : M₁ ≤ M₁')
    (hε : ε₃ ≤ ε₃') (hε' : 0 ≤ ε₃') (hQ : 0 ≤ lamQ) (hQQ : lamQ ≤ lamQ') (hΘ : Θr ≤ Θr') :
    M2 η₂ M₁ ε₃ lamQ Θr ≤ M2 η₂ M₁' ε₃' lamQ' Θr' := by
  unfold M2
  gcongr

/-- `M₃` grows with `Θ_Q ≥ 0`, with `G` and with `I`, when the bound of `G` is nonnegative. -/
theorem M3_le_M3 {ΘQ ΘQ' G G' I I' : ℝ} (hΘ : 0 ≤ ΘQ) (hΘΘ : ΘQ ≤ ΘQ') (hG : G ≤ G')
    (hG' : 0 ≤ G') (hI : I ≤ I') (hI' : 0 ≤ I') : M3 ΘQ G I ≤ M3 ΘQ' G' I' := by
  have hΘ' : 0 ≤ ΘQ' := hΘ.trans hΘΘ
  unfold M3
  refine add_le_add ((mul_le_mul_of_nonneg_left hG (sqrt_nonneg _)).trans ?_)
    ((mul_le_mul_of_nonneg_left hI hΘ).trans ?_) <;> gcongr

/-- The lower bound of `c^U` grows with `K₄`, `R`, `Θ_φ` and `Θ_∇φ`. -/
theorem cLower_le_cLower {K₄ K₄' R R' η Θφ Θφ' Θdφ Θdφ' : ℝ} (hK : 0 ≤ K₄) (hKK : K₄ ≤ K₄')
    (hR : 0 ≤ R) (hRR : R ≤ R') (hη : 0 ≤ η) (hΘφ : Θφ ≤ Θφ') (hΘ : 0 ≤ Θdφ)
    (hΘΘ : Θdφ ≤ Θdφ') : cLower K₄ R η Θφ Θdφ ≤ cLower K₄' R' η Θφ' Θdφ' := by
  have hK' : 0 ≤ K₄' := hK.trans hKK
  have hR' : 0 ≤ R' := hR.trans hRR
  unfold cLower
  gcongr

/-- `J` is nonnegative for nonnegative coefficients with `4ab > c²`. -/
theorem J_nonneg {a b c ε p q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : 0 < 4 * a * b - c ^ 2)
    (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ J a b c ε p q := by
  unfold J
  positivity

/-- `J` grows with `ε`, `p` and `q`. -/
theorem J_le_J {a b c ε ε' p p' q q' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 0 < 4 * a * b - c ^ 2) (hε : 0 ≤ ε) (hεε : ε ≤ ε') (hp : 0 ≤ p) (hpp : p ≤ p')
    (hq : 0 ≤ q) (hqq : q ≤ q') : J a b c ε p q ≤ J a b c ε' p' q' := by
  have hε' : 0 ≤ ε' := hε.trans hεε
  have hp' : 0 ≤ p' := hp.trans hpp
  have hq' : 0 ≤ q' := hq.trans hqq
  unfold J
  gcongr

/-! ## The radius of the profile ball -/

/-- `R_U` is nonnegative when `a`, `b`, `ε` are. -/
theorem RU_nonneg {a b M₃ ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) : 0 ≤ RU a b M₃ ε := by
  unfold RU
  positivity

/-- `R_U` shrinks when `M₄` is replaced by a lower bound `m ≥ 0`: `R_U ≤ 2 √η ε / (a + √m)`,
the step of (4.93). -/
theorem RU_le {a b M₃ ε m : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hm : m ≤ M4 a M₃ ε) :
    RU a b M₃ ε ≤ 2 * √(a / b) * ε / (a + √m) := by
  unfold RU
  gcongr

/-- **The radius of (4.35) is a root of the invariance quadratic** (p. 36): for `a, b > 0` and
`M₄ ≥ 0`, with `η = a / b`, `ε + (M₃ / η) R_U² = b √η R_U`. With `s = √M₄` both sides are
`2 a ε / (a + s)`, because `s² = a² - 4 M₃ ε`. -/
theorem RU_root {a b M₃ ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M4 a M₃ ε) :
    ε + M₃ / (a / b) * RU a b M₃ ε ^ 2 = b * √(a / b) * RU a b M₃ ε := by
  have hs0 : 0 ≤ √(M4 a M₃ ε) := sqrt_nonneg _
  have hs2 : √(M4 a M₃ ε) ^ 2 = a ^ 2 - 4 * M₃ * ε := by rw [sq_sqrt hM, M4]
  have hu2 : √(a / b) ^ 2 = a / b := sq_sqrt (div_pos ha hb).le
  have hden : a + √(M4 a M₃ ε) ≠ 0 := by positivity
  unfold RU
  generalize √(M4 a M₃ ε) = s at hs0 hs2 hden
  generalize √(a / b) = u at hu2
  have h1 : M₃ / (a / b) * (2 * u * ε / (a + s)) ^ 2 = 4 * M₃ * ε ^ 2 / (a + s) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hu2]
    field_simp
    ring
  have h2 : b * u * (2 * u * ε / (a + s)) = 2 * a * ε / (a + s) := by
    rw [show b * u * (2 * u * ε / (a + s)) = 2 * (b * u ^ 2) * ε / (a + s) by ring, hu2]
    field_simp
  rw [h1, h2]
  field_simp
  linear_combination ε * hs2

/-- **The radius of (4.35) is the smaller root** (p. 44, "The exact radius in (4.93) is the
smaller root of the invariance quadratic"): for `a, b > 0`, `M₃, ε ≥ 0` and `M₄ ≥ 0`, every `R`
with `ε + (M₃ / η) R² ≤ b √η R` satisfies `R_U ≤ R`. A smaller `R` would put the quadratic
`M₃ R² - a √η R + ε η` below its value `0` at `R_U` on the side where it decreases. -/
theorem RU_le_of_invariant {a b M₃ ε R : ℝ} (ha : 0 < a) (hb : 0 < b) (hM₃ : 0 ≤ M₃)
    (hM : 0 ≤ M4 a M₃ ε) (hR : ε + M₃ / (a / b) * R ^ 2 ≤ b * √(a / b) * R) :
    RU a b M₃ ε ≤ R := by
  have hroot := RU_root ha hb hM
  have hs0 : 0 ≤ √(M4 a M₃ ε) := sqrt_nonneg _
  have hs2 : √(M4 a M₃ ε) ^ 2 = a ^ 2 - 4 * M₃ * ε := by rw [sq_sqrt hM, M4]
  have hη : 0 < a / b := div_pos ha hb
  have hu0 : 0 < √(a / b) := sqrt_pos.2 hη
  have hu2 : √(a / b) ^ 2 = a / b := sq_sqrt hη.le
  have hR₀ : RU a b M₃ ε * (a + √(M4 a M₃ ε)) = 2 * √(a / b) * ε := by
    unfold RU
    field_simp
  generalize RU a b M₃ ε = R₀ at hroot hR₀ ⊢
  generalize √(M4 a M₃ ε) = s at hs0 hs2 hR₀
  generalize √(a / b) = u at hu0 hu2 hroot hR hR₀
  have hbu : b * u ^ 2 = a := by rw [hu2]; field_simp
  -- The quadratic `g R = M₃ R² - a u R + ε u²` is `≤ 0` at `R` and `0` at `R₀`.
  have hg : M₃ * R ^ 2 - a * u * R + ε * u ^ 2 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hR (sq_nonneg u)
    rw [← hu2] at h
    have e1 : u ^ 2 * (ε + M₃ / u ^ 2 * R ^ 2) = ε * u ^ 2 + M₃ * R ^ 2 := by field_simp
    have e2 : u ^ 2 * (b * u * R) = a * u * R := by rw [← hbu]; ring
    rw [e1, e2] at h
    linarith
  have hg₀ : M₃ * R₀ ^ 2 - a * u * R₀ + ε * u ^ 2 = 0 := by
    have h : u ^ 2 * (ε + M₃ / (a / b) * R₀ ^ 2) = u ^ 2 * (b * u * R₀) := by rw [hroot]
    rw [← hu2] at h
    have e1 : u ^ 2 * (ε + M₃ / u ^ 2 * R₀ ^ 2) = ε * u ^ 2 + M₃ * R₀ ^ 2 := by field_simp
    have e2 : u ^ 2 * (b * u * R₀) = a * u * R₀ := by rw [← hbu]; ring
    rw [e1, e2] at h
    linarith
  by_contra hlt
  rw [not_le] at hlt
  -- `g R - g R₀ = (R₀ - R) (a u - M₃ (R + R₀)) ≤ 0` with `R < R₀` gives `a u ≤ M₃ (R + R₀)`.
  have h1 : a * u ≤ M₃ * (R + R₀) := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]
  -- Then `a (a + s) < 4 M₃ ε = a² - s²`, which is impossible for `s ≥ 0`.
  rcases hM₃.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul] at h1
    exact absurd h1 (not_le.2 (mul_pos ha hu0))
  · have h2 : a * u < 2 * M₃ * R₀ := by nlinarith
    have h3 : a * u * (a + s) < 2 * M₃ * (2 * u * ε) := by
      rw [← hR₀]
      nlinarith [mul_lt_mul_of_pos_right h2 (add_pos_of_pos_of_nonneg ha hs0)]
    nlinarith [mul_nonneg ha.le hs0, mul_pos hu0 ha, mul_nonneg hu0.le (mul_nonneg ha.le hs0),
      mul_nonneg hu0.le (sq_nonneg s)]

/-! ## The consequences of Assumption 7 -/

namespace EigenpairBoundedMapping

variable {η R a b c Θs M₅ ε₅ εhat : ℝ}

/-- Under Assumption 7 with `c ≥ 0` the gradient coefficient is positive (p. 41). -/
theorem b_pos (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c) : 0 < b :=
  lt_of_le_of_lt (div_nonneg hc (by positivity)) h.lt_b

/-- Under Assumption 7, `ã > η b`: the first factor of (4.59) is positive because the second
is. -/
theorem lt_aTilde (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) :
    η * b < aTilde a Θs M₅ ε₅ η R := by
  have h0 : (0 : ℝ) ≤ εhat ^ 2 / (4 * R ^ 2) := by positivity
  have h1 := pos_of_mul_pos_left (lt_of_le_of_lt h0 h.capacity) (sub_pos.2 h.lt_b).le
  linarith

/-- Under Assumption 7 with `c ≥ 0` the mass coefficient `ã` is positive (p. 41). -/
theorem aTilde_pos (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c) :
    0 < aTilde a Θs M₅ ε₅ η R :=
  (mul_pos h.η_pos (h.b_pos hc)).trans h.lt_aTilde

/-- Under Assumption 7 with `c ≥ 0`, `c² < 4 ã b` (p. 41): the form of (4.62) is elliptic. -/
theorem sq_lt (h : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c) :
    c ^ 2 < 4 * aTilde a Θs M₅ ε₅ η R * b := by
  have hb := h.b_pos hc
  have hu0 : 0 < √η := sqrt_pos.2 h.η_pos
  have hu2 : √η ^ 2 = η := sq_sqrt h.η_pos.le
  have h1 : c < 2 * √η * b := by
    have := h.lt_b
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have h2 : c ^ 2 < (2 * √η * b) ^ 2 := pow_lt_pow_left₀ h1 hc two_ne_zero
  have h3 : (2 * √η * b) ^ 2 = 4 * (η * b) * b := by rw [mul_pow, mul_pow, hu2]; ring
  nlinarith [h.lt_aTilde]

end EigenpairBoundedMapping

end NavierStokes.Nonuniqueness.Exact
