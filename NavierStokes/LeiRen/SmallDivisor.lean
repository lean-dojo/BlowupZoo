/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Torus.Charts.DiophantineGraph
import Questions.NavierStokes

/-!
# The small-divisor bound with the constants `3/2 + √2` and `1 + 2 √2`

## Motivation

How small can a divisor `v · (m, n)` of the inverse directional derivatives on the torus be, and
with which constant? The torus directions `v_r = (1, 1 - √2)` and `v_t = (√2 - 1, 1)` of the
construction pair with an integer frequency `(m, n)` to the symbols
`v_r · (m, n) = (m + n) - n √2` and `v_t · (m, n) = (n - m) + m √2`. The default library proves
the small-divisor bound (6.7) of the paper that it formalizes, where the constant `c` has no
value, with the constant `6`: `|1 / (v · (m, n))| ≤ 6 (1 + |(m, n)|)` for `(m, n) ≠ 0`
(`NavierStokes.DiophantineGraph.radial_reciprocal_bound`, `time_reciprocal_bound`), with the
Euclidean length `|(m, n)|`. Lei and Ren prove the same bound with the constant `1 + 2 √2`, about
`3.83`. This module proves it with the constant `3/2 + √2`, about `2.91`, in a form in which only
one coordinate of the frequency enters, and shows for both directions that this constant is the
best one in that form.

The module serves question `zoom` (Hou's fifth question): up to the constant `1 / (2πi)` the
reciprocal symbol is the factor by which the inverse of a directional derivative multiplies the
Fourier mode of frequency `(m, n)` of a source on the torus. So the bound says how strongly this
inversion can amplify the high modes of the waves, which a computation that zooms in would have
to resolve.

## The idea

A symbol is a number `s = p + q √2` with integers `p` and `q`, not both zero. Its conjugate is
`s - 2 √2 q`, and the product of the two is the nonzero integer `p² - 2 q²`, so the product is
at least one in absolute value. If `|s| ≤ (3/2 - √2) |q|`, the conjugate is at most
`(3/2 + √2) |q|` in absolute value, and the product gives the bound. Otherwise
`|s| |q| (3/2 + √2) > q² / 4`, which settles `|q| ≥ 2`, and for `|q| = 1` the distance `√2 - 1`
from `√2` to the integers does. The argument is a variant of the one of Lei and Ren. The
reciprocal symbols grow at most linearly in the frequency; this is a loss of one order in the
multiplier of the inverse directional operators. The constant cannot be lowered, because at one
frequency the bound is an equality.

## Main results

The bounds for the symbols are for all integers `m`, `n`, not both zero.

* **general lemma** `NavierStokes.LeiRen.SmallDivisor.one_le_sharp_mul_abs_quadraticForm`:
  `1 ≤ (3/2 + √2) max(1, |q|) |p + q √2|` for integers `p`, `q`, not both zero.
  `NavierStokes.LeiRen.SmallDivisor.one_le_mul_abs_quadraticForm`: the same with `1 + 2 √2`.
* **general lemma** `NavierStokes.LeiRen.SmallDivisor.abs_inv_radialSymbol_le_sharp`,
  `NavierStokes.LeiRen.SmallDivisor.abs_inv_timeSymbol_le_sharp`:
  `|1 / (v_r · (m, n))| ≤ (3/2 + √2) max(1, |n|)` and
  `|1 / (v_t · (m, n))| ≤ (3/2 + √2) max(1, |m|)`. Only one coordinate of the frequency enters.
* **general lemma** `NavierStokes.LeiRen.SmallDivisor.not_forall_abs_inv_radialSymbol_le_max`,
  `NavierStokes.LeiRen.SmallDivisor.not_forall_abs_inv_timeSymbol_le_max`: every constant
  `C < 3/2 + √2` fails the bound `|1 / (v_r · (m, n))| ≤ C max(1, |n|)` at some `(m, n) ≠ 0`,
  and every such constant fails the bound for `v_t` with `max(1, |m|)`. The witness is one
  frequency for each direction (`abs_inv_radialSymbol_one_two`,
  `abs_inv_timeSymbol_neg_two_one`): at `(1, 2)` the bound for `v_r` is the equality
  `|1 / (v_r · (1, 2))| = (3/2 + √2) · 2`, and at `(-2, 1)` the bound for `v_t` is the same
  equality, with the same symbol `3 - 2 √2`.
* **general lemma** `NavierStokes.LeiRen.SmallDivisor.abs_inv_radialSymbol_le_max`,
  `NavierStokes.LeiRen.SmallDivisor.abs_inv_timeSymbol_le_max`: the same two bounds with the
  constant `1 + 2 √2` of Lei and Ren.
* **general lemma** `NavierStokes.LeiRen.SmallDivisor.abs_inv_radialSymbol_le`,
  `NavierStokes.LeiRen.SmallDivisor.abs_inv_timeSymbol_le`: the bound of Lei and Ren in the form
  of the default library, `|1 / (v · (m, n))| ≤ (1 + 2 √2) (1 + |(m, n)|)`. Read as a lower
  bound for the symbol, this is `|v · (m, n)| ≥ 1 / ((1 + 2 √2) (1 + |(m, n)|))`, the form of Lei
  and Ren. Here `3/2 + √2 ≤ 1 + 2 √2 < 383 / 100` (`sharp_le`, `constant_lt`), so the bounds of
  this module have constants below `3.83`, where the default library has `6`.

## Relations

* `one_le_sharp_mul_abs_quadraticForm` uses
  `NavierStokes.DiophantineGraph.conjugate_product_lower` of the default library: the product of
  a symbol and its conjugate is at least one in absolute value. `abs_inv_radialSymbol_le_sharp`
  and `abs_inv_timeSymbol_le_sharp` are its cases `(p, q) = (m + n, -n)` and `(n - m, m)`.
  `one_le_mul_abs_quadraticForm` follows from it by `sharp_le`.
* `abs_inv_radialSymbol_le_max` follows from `abs_inv_radialSymbol_le_sharp` by `sharp_le`, and
  `abs_inv_radialSymbol_le` follows from `abs_inv_radialSymbol_le_max` by
  `max_le_one_add_frequencyLength`. The same holds for `v_t`.
* The bounds `NavierStokes.DiophantineGraph.radial_reciprocal_bound` and `time_reciprocal_bound`
  of the default library, with the constant `6`, are corollaries: the `example` at the end
  proves both from `abs_inv_radialSymbol_le`, `abs_inv_timeSymbol_le` and `constant_lt`.
* `NavierStokes.LeiRen.TorusInverse.norm_multiplier_le_weight` uses the two sharp bounds for the
  multiplier of the torus inverse.

## What stays open

* These are statements about the two fixed directions.
* The default library uses its bound, with the constant `6`, in the estimates for the inverse
  directional operators, whose jet estimate asks for five more derivatives of the source. This
  module improves the constant only and leaves those estimates unchanged; they still use `6`.
* The constant `3/2 + √2` is the best one in the form with the maximum of `1` and one
  coordinate, for both directions. The form with `1 + |(m, n)|` is stated with the constant of
  Lei and Ren only; `3/2 + √2` holds there too (by `max_le_one_add_frequencyLength`), and nothing
  is proved about the best constant in that form.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part II*,
  arXiv:2611.06869, Lemma 2.1, estimate (2.12).
* OpenAI, *Finite time blowup for Navier–Stokes*, Section 6.1, the small-divisor bound (6.7).
-/

noncomputable section

namespace NavierStokes.LeiRen.SmallDivisor

open NavierStokes.DiophantineGraph

/-- `1.41 < √2 < 1.415`. -/
theorem sqrt_two_mem : 141 / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The constant of Lei and Ren is below `3.83`: `1 + 2 √2 < 383 / 100`.

Why it matters: it gives the decimal value that the texts quote, and the `example` at the end of
the module uses it to recover the constant `6` of the default library.
Proof idea: `√2 < 1.415`. -/
theorem constant_lt : 1 + 2 * Real.sqrt 2 < 383 / 100 := by
  linarith [sqrt_two_mem.2]

/-- The sharp constant is at most the constant of Lei and Ren: `3/2 + √2 ≤ 1 + 2 √2`.

Why it matters: the bounds with the constant of Lei and Ren follow from the sharp ones.
Proof idea: the inequality is `1/2 ≤ √2`, and `1.41 < √2`. -/
theorem sharp_le : 3 / 2 + Real.sqrt 2 ≤ 1 + 2 * Real.sqrt 2 := by
  linarith [sqrt_two_mem.1]

/-- The distance from `√2` to the integers is at least `√2 - 1`: for every integer `p`,
`√2 - 1 ≤ |p + √2|`. -/
theorem sqrt_two_sub_one_le_abs (p : ℤ) : Real.sqrt 2 - 1 ≤ |(p : ℝ) + Real.sqrt 2| := by
  obtain ⟨h1, h2⟩ := sqrt_two_mem
  rcases le_or_gt (-1) p with hp | hp
  · have hp' : (-1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact le_trans (by linarith) (le_abs_self _)
  · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast (show p ≤ -2 by omega)
    exact le_trans (by linarith) (neg_le_abs _)

/-- **The small-divisor bound for a quadratic integer, with the sharp constant.** For integers
`p`, `q`, not both zero, `1 ≤ (3/2 + √2) max(1, |q|) |p + q √2|`.

Why it matters: both symbols of the construction are numbers `p + q √2`, so this one inequality
gives the bounds for both directions.
Proof idea: the product of `p + q √2` and its conjugate `p - q √2` is a nonzero integer. For
`q = 0` the number is a nonzero integer. If `|p + q √2| ≤ (3/2 - √2) |q|`, the conjugate is at
most `(3/2 + √2) |q|`. Otherwise `(3/2 + √2)(3/2 - √2) = 1/4` settles `|q| ≥ 2`, and for
`|q| = 1` the distance `√2 - 1` from `√2` to the integers does. -/
theorem one_le_sharp_mul_abs_quadraticForm (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ (3 / 2 + Real.sqrt 2) * max 1 |(q : ℝ)| * |quadraticForm p q| := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_mem
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ |quadraticForm p q| := abs_nonneg _
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := hpq.resolve_right (by simp)
    have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
    have hsp : quadraticForm p 0 = (p : ℝ) := by simp [quadraticForm]
    rw [hsp, Int.cast_zero, abs_zero, max_eq_left zero_le_one]
    nlinarith
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    rw [max_eq_right hq1]
    have hprod := conjugate_product_lower p q hpq
    have hsc : quadraticForm p (-q) = quadraticForm p q - 2 * Real.sqrt 2 * (q : ℝ) := by
      simp only [quadraticForm, Int.cast_neg]
      ring
    have hcabs : |quadraticForm p (-q)| ≤
        |quadraticForm p q| + 2 * Real.sqrt 2 * |(q : ℝ)| := by
      rw [hsc]
      calc |quadraticForm p q - 2 * Real.sqrt 2 * (q : ℝ)|
          ≤ |quadraticForm p q| + |2 * Real.sqrt 2 * (q : ℝ)| := abs_sub _ _
        _ = |quadraticForm p q| + 2 * Real.sqrt 2 * |(q : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
    by_cases hsmall : |quadraticForm p q| ≤ (3 / 2 - Real.sqrt 2) * |(q : ℝ)|
    · -- the conjugate is at most `(3/2 + √2) |q|`
      have hc : |quadraticForm p (-q)| ≤ (3 / 2 + Real.sqrt 2) * |(q : ℝ)| := by linarith
      calc (1 : ℝ) ≤ |quadraticForm p q| * |quadraticForm p (-q)| := hprod
        _ ≤ |quadraticForm p q| * ((3 / 2 + Real.sqrt 2) * |(q : ℝ)|) :=
            mul_le_mul_of_nonneg_left hc hs0
        _ = (3 / 2 + Real.sqrt 2) * |(q : ℝ)| * |quadraticForm p q| := by ring
    · have hbig : (3 / 2 - Real.sqrt 2) * |(q : ℝ)| < |quadraticForm p q| := lt_of_not_ge hsmall
      by_cases hq2 : (2 : ℝ) ≤ |(q : ℝ)|
      · -- `(3/2 + √2) (3/2 - √2) = 1/4` and `q² ≥ 4`
        have h1 : (3 / 2 + Real.sqrt 2) * |(q : ℝ)| * ((3 / 2 - Real.sqrt 2) * |(q : ℝ)|) ≤
            (3 / 2 + Real.sqrt 2) * |(q : ℝ)| * |quadraticForm p q| :=
          mul_le_mul_of_nonneg_left hbig.le (by positivity)
        have h2 : (3 / 2 + Real.sqrt 2) * |(q : ℝ)| * ((3 / 2 - Real.sqrt 2) * |(q : ℝ)|) =
            |(q : ℝ)| ^ 2 / 4 := by
          have h3 : (3 / 2 + Real.sqrt 2) * (3 / 2 - Real.sqrt 2) = 1 / 4 := by nlinarith
          calc (3 / 2 + Real.sqrt 2) * |(q : ℝ)| * ((3 / 2 - Real.sqrt 2) * |(q : ℝ)|)
              = (3 / 2 + Real.sqrt 2) * (3 / 2 - Real.sqrt 2) * |(q : ℝ)| ^ 2 := by ring
            _ = |(q : ℝ)| ^ 2 / 4 := by rw [h3]; ring
        nlinarith
      · -- `|q| = 1`: the distance from `√2` to the integers
        have hqabs : |q| = 1 := by
          have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
          have h2 : |q| < 2 := by
            have h3 : ((|q| : ℤ) : ℝ) < 2 := by
              rw [Int.cast_abs]
              exact lt_of_not_ge hq2
            exact_mod_cast h3
          omega
        have hs : Real.sqrt 2 - 1 ≤ |quadraticForm p q| := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hqabs with h | h
          · subst h
            have h4 := sqrt_two_sub_one_le_abs p
            simpa [quadraticForm] using h4
          · subst h
            have h4 := sqrt_two_sub_one_le_abs (-p)
            have he : quadraticForm p (-1) = -(((-p : ℤ) : ℝ) + Real.sqrt 2) := by
              simp only [quadraticForm, Int.cast_neg, Int.cast_one]
              ring
            rw [he, abs_neg]
            exact h4
        have hq1' : |(q : ℝ)| = 1 := by
          have h5 : ((|q| : ℤ) : ℝ) = 1 := by exact_mod_cast hqabs
          rwa [Int.cast_abs] at h5
        rw [hq1', mul_one]
        nlinarith

/-- The small-divisor bound for a quadratic integer with the constant of Lei and Ren: for
integers `p`, `q`, not both zero, `1 ≤ (1 + 2 √2) max(1, |q|) |p + q √2|`. -/
theorem one_le_mul_abs_quadraticForm (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ (1 + 2 * Real.sqrt 2) * max 1 |(q : ℝ)| * |quadraticForm p q| := by
  have h := one_le_sharp_mul_abs_quadraticForm p q hpq
  have hm : (0 : ℝ) ≤ max 1 |(q : ℝ)| * |quadraticForm p q| :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right sharp_le hm]

/-- **The small-divisor bound for `v_r` with the sharp constant.** For `(m, n) ≠ 0`:
`|1 / (v_r · (m, n))| ≤ (3/2 + √2) max(1, |n|)`.

Why it matters: this is the bound (6.7) of the paper for `v_r` with an explicit constant,
`3/2 + √2 ≈ 2.914`, and only the coordinate `n` of the frequency enters. The constant is the
best one in this form (`not_forall_abs_inv_radialSymbol_le_max`).
Proof idea: `v_r · (m, n) = (m + n) - n √2`, so this is
`one_le_sharp_mul_abs_quadraticForm` at `(p, q) = (m + n, -n)`. -/
@[answers zoom : lemma]
theorem abs_inv_radialSymbol_le_sharp (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ (3 / 2 + Real.sqrt 2) * max 1 |(n : ℝ)| := by
  have hpq : m + n ≠ 0 ∨ -n ≠ 0 := by omega
  have h := one_le_sharp_mul_abs_quadraticForm (m + n) (-n) hpq
  rw [Int.cast_neg, abs_neg] at h
  have hs : 0 < |radialSymbol m n| := abs_pos.mpr (radialSymbol_ne_zero m n hmn)
  rw [abs_div, abs_one, div_le_iff₀ hs]
  exact h

/-- **The small-divisor bound for `v_t` with the sharp constant.** For `(m, n) ≠ 0`:
`|1 / (v_t · (m, n))| ≤ (3/2 + √2) max(1, |m|)`.

Why it matters: this is the bound (6.7) of the paper for `v_t` with an explicit constant, and
only the coordinate `m` of the frequency enters. The constant is the best one in this form
(`not_forall_abs_inv_timeSymbol_le_max`).
Proof idea: `v_t · (m, n) = (n - m) + m √2`, so this is
`one_le_sharp_mul_abs_quadraticForm` at `(p, q) = (n - m, m)`. -/
theorem abs_inv_timeSymbol_le_sharp (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / timeSymbol m n| ≤ (3 / 2 + Real.sqrt 2) * max 1 |(m : ℝ)| := by
  have hpq : n - m ≠ 0 ∨ m ≠ 0 := by omega
  have h := one_le_sharp_mul_abs_quadraticForm (n - m) m hpq
  have hs : 0 < |timeSymbol m n| := abs_pos.mpr (timeSymbol_ne_zero m n hmn)
  rw [abs_div, abs_one, div_le_iff₀ hs]
  exact h

/-- At the frequency `(1, 2)` the sharp bound for `v_r` is an equality:
`|1 / (v_r · (1, 2))| = (3/2 + √2) · 2`.

Why it matters: this one frequency shows that the constant `3/2 + √2` cannot be lowered.
Proof idea: `v_r · (1, 2) = 3 - 2 √2`, and `1 / (3 - 2 √2) = 3 + 2 √2`. -/
theorem abs_inv_radialSymbol_one_two :
    |1 / radialSymbol 1 2| = (3 / 2 + Real.sqrt 2) * 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_mem
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hval : radialSymbol 1 2 = 3 - 2 * Real.sqrt 2 := by
    rw [radialSymbol_formula]
    push_cast
    ring
  have hpos : 0 < 3 - 2 * Real.sqrt 2 := by linarith
  have hinv : 1 / (3 - 2 * Real.sqrt 2) = 3 + 2 * Real.sqrt 2 := by
    rw [div_eq_iff hpos.ne']
    nlinarith
  rw [hval, hinv, abs_of_pos (by positivity)]
  ring

/-- **For `v_r` no constant below `3/2 + √2` works in the form with `max(1, |n|)`.** No constant
`C < 3/2 + √2` satisfies `|1 / (v_r · (m, n))| ≤ C max(1, |n|)` for all `(m, n) ≠ 0`: the
frequency `(1, 2)` is a counterexample.

Why it matters: the constant of `abs_inv_radialSymbol_le_sharp` is the best one in its form.
Nothing is said about the best constant in the form with `1 + |(m, n)|`.
Proof idea: at `(1, 2)` the bound is an equality (`abs_inv_radialSymbol_one_two`). -/
@[answers zoom : lemma]
theorem not_forall_abs_inv_radialSymbol_le_max {C : ℝ} (hC : C < 3 / 2 + Real.sqrt 2) :
    ¬ ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → |1 / radialSymbol m n| ≤ C * max 1 |(n : ℝ)| := by
  intro h
  have h1 := h 1 2 (Or.inl one_ne_zero)
  have h3 : max (1 : ℝ) |((2 : ℤ) : ℝ)| = 2 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  rw [h3, abs_inv_radialSymbol_one_two] at h1
  linarith

/-- At the frequency `(-2, 1)` the sharp bound for `v_t` is an equality:
`|1 / (v_t · (-2, 1))| = (3/2 + √2) · 2`. The symbol is the number `3 - 2 √2`, the same as
`v_r · (1, 2)`.

Why it matters: this one frequency shows that the constant cannot be lowered for `v_t` either.
Proof idea: `v_t · (-2, 1) = v_r · (1, 2)`, then `abs_inv_radialSymbol_one_two`. -/
theorem abs_inv_timeSymbol_neg_two_one :
    |1 / timeSymbol (-2) 1| = (3 / 2 + Real.sqrt 2) * 2 := by
  have h : timeSymbol (-2) 1 = radialSymbol 1 2 := by
    change quadraticForm (1 - (-2)) (-2) = quadraticForm (1 + 2) (-2)
    norm_num
  rw [h, abs_inv_radialSymbol_one_two]

/-- **For `v_t` no constant below `3/2 + √2` works in the form with `max(1, |m|)`.** No constant
`C < 3/2 + √2` satisfies `|1 / (v_t · (m, n))| ≤ C max(1, |m|)` for all `(m, n) ≠ 0`: the
frequency `(-2, 1)` is a counterexample.

Why it matters: the constant of `abs_inv_timeSymbol_le_sharp` is the best one in its form.
Proof idea: at `(-2, 1)` the bound is an equality (`abs_inv_timeSymbol_neg_two_one`). -/
theorem not_forall_abs_inv_timeSymbol_le_max {C : ℝ} (hC : C < 3 / 2 + Real.sqrt 2) :
    ¬ ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → |1 / timeSymbol m n| ≤ C * max 1 |(m : ℝ)| := by
  intro h
  have h1 := h (-2) 1 (Or.inl (by norm_num))
  have h3 : max (1 : ℝ) |((-2 : ℤ) : ℝ)| = 2 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  rw [h3, abs_inv_timeSymbol_neg_two_one] at h1
  linarith

/-- For `(m, n) ≠ 0`: `|1 / (v_r · (m, n))| ≤ (1 + 2 √2) max(1, |n|)`.

Why it matters: it is the step from the sharp bound to the bound with the constant of Lei and
Ren.
Proof idea: `abs_inv_radialSymbol_le_sharp` and `3/2 + √2 ≤ 1 + 2 √2` (`sharp_le`). -/
theorem abs_inv_radialSymbol_le_max (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ (1 + 2 * Real.sqrt 2) * max 1 |(n : ℝ)| :=
  (abs_inv_radialSymbol_le_sharp m n hmn).trans
    (mul_le_mul_of_nonneg_right sharp_le (le_trans zero_le_one (le_max_left _ _)))

/-- For `(m, n) ≠ 0`: `|1 / (v_t · (m, n))| ≤ (1 + 2 √2) max(1, |m|)`.

Why it matters: it is the step from the sharp bound to the bound with the constant of Lei and
Ren.
Proof idea: `abs_inv_timeSymbol_le_sharp` and `3/2 + √2 ≤ 1 + 2 √2` (`sharp_le`). -/
theorem abs_inv_timeSymbol_le_max (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / timeSymbol m n| ≤ (1 + 2 * Real.sqrt 2) * max 1 |(m : ℝ)| :=
  (abs_inv_timeSymbol_le_sharp m n hmn).trans
    (mul_le_mul_of_nonneg_right sharp_le (le_trans zero_le_one (le_max_left _ _)))

/-- Each coordinate of a frequency is at most its Euclidean length, so
`max(1, |m|)` and `max(1, |n|)` are at most `1 + |(m, n)|`, for all integers `m`, `n`. -/
theorem max_le_one_add_frequencyLength (m n : ℤ) :
    max 1 |(m : ℝ)| ≤ 1 + frequencyLength m n ∧ max 1 |(n : ℝ)| ≤ 1 + frequencyLength m n := by
  have h0 : 0 ≤ frequencyLength m n := Real.sqrt_nonneg _
  have hm : |(m : ℝ)| ≤ frequencyLength m n :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (n : ℝ)])
  have hn : |(n : ℝ)| ≤ frequencyLength m n :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (m : ℝ)])
  exact ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩

/-- **The small-divisor bound for `v_r` with the constant of Lei and Ren.** For `(m, n) ≠ 0`:
`|1 / (v_r · (m, n))| ≤ (1 + 2 √2) (1 + |(m, n)|)`, with the Euclidean length `|(m, n)|`.

Why it matters: this is the bound in the form of the default library, which has the constant
`6`; here the constant is `1 + 2 √2 < 3.83`. It is valid and not optimal: `3/2 + √2` holds in
this form too.
Proof idea: `abs_inv_radialSymbol_le_max`, and `max(1, |n|) ≤ 1 + |(m, n)|`
(`max_le_one_add_frequencyLength`). -/
@[answers zoom : lemma]
theorem abs_inv_radialSymbol_le (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ (1 + 2 * Real.sqrt 2) * (1 + frequencyLength m n) :=
  (abs_inv_radialSymbol_le_max m n hmn).trans
    (mul_le_mul_of_nonneg_left (max_le_one_add_frequencyLength m n).2 (by positivity))

/-- **The small-divisor bound for `v_t` with the constant of Lei and Ren.** For `(m, n) ≠ 0`:
`|1 / (v_t · (m, n))| ≤ (1 + 2 √2) (1 + |(m, n)|)`, with the Euclidean length `|(m, n)|`.

Why it matters: this is the bound in the form of the default library, which has the constant
`6`; here the constant is `1 + 2 √2 < 3.83`.
Proof idea: `abs_inv_timeSymbol_le_max`, and `max(1, |m|) ≤ 1 + |(m, n)|`
(`max_le_one_add_frequencyLength`). -/
theorem abs_inv_timeSymbol_le (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / timeSymbol m n| ≤ (1 + 2 * Real.sqrt 2) * (1 + frequencyLength m n) :=
  (abs_inv_timeSymbol_le_max m n hmn).trans
    (mul_le_mul_of_nonneg_left (max_le_one_add_frequencyLength m n).1 (by positivity))

/-- The bounds of the default library, with the constant `6`, are corollaries. -/
example (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ 6 * (1 + frequencyLength m n) ∧
      |1 / timeSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
  have h0 : 0 ≤ frequencyLength m n := Real.sqrt_nonneg _
  have hc : 1 + 2 * Real.sqrt 2 ≤ 6 := by linarith [constant_lt]
  exact ⟨(abs_inv_radialSymbol_le m n hmn).trans
      (mul_le_mul_of_nonneg_right hc (by linarith)),
    (abs_inv_timeSymbol_le m n hmn).trans (mul_le_mul_of_nonneg_right hc (by linarith))⟩

end NavierStokes.LeiRen.SmallDivisor

end
