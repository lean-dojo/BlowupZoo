/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Margins
import NavierStokes.Experiments.Thresholds
import NavierStokes.Robustness.Precision
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# Orders of the expansion next to `1` in `p` digits

## Motivation

Which terms of the expansion of the construction does one rounded sum `round (1 + x)` keep at a
pulse band, as a function of the precision, of the order of the term and of the band? This is
a part of question `precision` (Hou's sixth question: how many digits would a computation need
to see the waves beside the vortex?) and of the thought experiment `precision` of the site
(arithmetic precision).

The terms of the construction are graded by their order in the small parameter `ε = Q^h`
(`Q = 2⁻ⁿ` at band `n`) and in the slow scale `S = n²`. This file takes the *monomial*
`order α b h n = ε^α S^b`, a term of order `ε^α S^b` with constant one, and proves when it is
absorbed next to `1`. The precision `p`, the radix, the exponents `α` and `b` and the band `n`
are parameters of every general statement; the numbers of the experiment are corollaries. The
monomial contains no velocity, residual or coefficient of the construction.

## The idea

A summand next to one is lost by a rounded addition when it is below half the grid step of the
format next to one. So the question is how small the monomial is at a pulse band. Two facts
about the pulse bands of the Lean construction answer it. The first is the inequality
`√ε (n⁴ - 1) ≤ 1`, which bounds the monomial by a function of the band alone,
`(n⁴ - 1)^(-2α) n^(2b)`, and this function decreases with the band when `0 ≤ b ≤ 4 α`. The second
is a lower bound for the band, `n ≥ 5708 · 10⁶⁶`. The bound at this number is at most
`2^(-bits α b)` with `bits α b = 2 α · 926.9 - 2 b · 231.73`, so the monomial is lost at every
pulse band in the binary precisions below about `bits α b`. Each number of the experiment is
this count of digits for one pair of exponents.

Two statements need no condition on the band. The monomial `ε^α` is the power `2^(-α h n)` of
two, so the sharp rounding law next to one gives an exact threshold for it. And for `α > 0` the
monomial tends to zero along the bands, whatever the power of `S`, so every multiple of it is
lost from some band on in every precision.

## Main results

Definitions:

* **definition** `NavierStokes.Experiments.Orders.order`: `order α b h n = ε^α S^b`, with
  `ε = ChartScales.epsilon h n` and `S = ChartScales.S n`.
* **definition** `NavierStokes.Experiments.Orders.bound`: `bound α b x = (x⁴ - 1)^(-2α) x^(2b)`,
  a comparison formula. It bounds `order α b h n` at `x = n` when `LargeBand h M u n` and `α ≥ 0`
  (`order_le`).
* **definition** `NavierStokes.Experiments.Orders.firstBand`: `firstBand = 5708 · 10⁶⁶`, a lower
  bound for the pulse bands of the selected construction. It is not the first pulse band, which
  is not computed.
* **definition** `NavierStokes.Experiments.Orders.bits`: `bits α b = 2 α · 926.9 - 2 b · 231.73`,
  for `α, b ≥ 0` a lower bound for `-log₂ (bound α b firstBand)`.
* **definition** `NavierStokes.Experiments.Orders.generation`:
  `generation a h p = (√(h² + 16 a p) - h) / (4 a)`, for `a > 0` and `h, p ≥ 0` the nonnegative
  root of `h x / 2 + a x² = p`.

For every band `n` with `BasePhaseGeometry.LargeBand h M u n` (the numerical conditions of the
Lean construction on a pulse band). These bands are a family:

* **family** `NavierStokes.Experiments.Orders.order_le`: `order α b h n ≤ bound α b n` for
  `α ≥ 0` and every real `b`. This uses only `√ε (n⁴ - 1) ≤ 1`
  (`FirstBand.sqrt_epsilon_mul_le`).
* **general lemma** `NavierStokes.Experiments.Orders.bound_anti`: `bound α b` is antitone on
  `(1, ∞)` when `0 ≤ b ≤ 4 α`.
* **family** `NavierStokes.Experiments.Orders.lost`: under `LargeBand h M u n` and `α ≥ 0`, for
  every radix `β`, every precision `p ≥ 1` with unbounded exponents (Flocq's FLX) and every
  round-to-nearest rule: if `bound α b n < β^(-p) / 2`, then `1 + c · order α b h n` rounds to
  `1` for every real `c` with `|c| ≤ 1`. `lost_of_le`: for `0 ≤ b ≤ 4 α` it is enough to check
  the hypothesis at a lower bound `n₀ > 1` of the band.
* **family** `NavierStokes.Experiments.Orders.lost_of_nonneg`: for the multiples with
  `0 ≤ c ≤ 1` the hypothesis `bound α b n < β^(1-p) / 2` is enough.
* **family** `NavierStokes.Experiments.Orders.band_ge`: if `M ≥ 4,557,000` then
  `n ≥ 5708 · 10⁶⁶`. `NavierStokes.FirstBand` has `5 · 10⁶⁹` from the same inequality, which
  gives `5.7087… · 10⁶⁹`.
* **general lemma** `NavierStokes.Experiments.Orders.bound_firstBand_le`:
  `bound α b firstBand ≤ 2^(-bits α b)` for `α, b ≥ 0`.
* **family** `NavierStokes.Experiments.Orders.lost_binary`: in radix `2`, if `M ≥ 4,557,000`,
  `0 ≤ b ≤ 4 α` and `p + 1 < bits α b`, then `1 + c · order α b h n` rounds to `1` for every
  `|c| ≤ 1`; `lost_binary_of_nonneg`: for `0 ≤ c ≤ 1` the hypothesis `p < bits α b` is enough.
* **family** `NavierStokes.Experiments.Orders.slot_ratio_le`: for `h ≥ 0` and `r ≥ 0`,
  `r ε / c_i ≤ T_g r · bound 1 1 n`, where `c_i` is the time coefficient of the band.

Without a condition on the band, in the same format and for every round-to-nearest rule:

* **family** `NavierStokes.Experiments.Orders.monomial_lost_iff`: in radix `2`, for all real
  `h`, `α` and every band `n` with `α h n ≠ p`: `round (1 + ε^α) = 1` if and only if
  `p < α h n`. This is the rule "a term of order `ε^α` is kept at band `n` only while
  `α h n < p`" of the experiment, as an exact statement for the monomial with constant one.
* **general lemma** `NavierStokes.Experiments.Orders.eventually_lost`: for `h > 0`, `α > 0`, every
  real `b` and every bound `K` for the coefficient, in every radix and every precision: for all
  bands `n` from some band on, `1 + c ε^α S^b` rounds to `1` for every `|c| ≤ K`. So no finite
  precision keeps a term of positive order in `ε` at all bands, whatever its constant and its
  power of `S`.
* **general lemma** `NavierStokes.Experiments.Orders.exists_kept`: for every `x > 0` and every radix
  there is a precision from which on `round (1 + x) ≥ 1 + β^(1-p)`: every fixed positive term
  changes the sum at high precision.

The numbers of the experiment (radix `2`, every round-to-nearest rule, every band from the band
threshold of the selected construction on, every `|c| ≤ 1`). Each is a statement about a
monomial at the bands of the selected construction; the comments say which quantity of the
construction has that order in the classes of the paper:

* **construction** `NavierStokes.Experiments.Orders.selected_band_ge`,
  `selected_lost_binary`: every band from the band threshold of the selected construction on is
  at least `5708 · 10⁶⁶`, and `lost_binary` holds at every such band.
* **construction** `NavierStokes.Experiments.Orders.selected_wave_lost`: `ε^(1/2) S^(1/4)` (the
  order of the wave amplitude) is lost for `p ≤ 810` (`bits (1/2) (1/4) = 811.035`);
  `selected_wave_lost_of_nonneg`: for `0 ≤ c ≤ 1` it is lost for `p ≤ 811`.
* **construction** `NavierStokes.Experiments.Orders.selected_stage_lost`: `ε^((7 + j)/10)` (the
  order in `ε` of the class of the residual of stage `j`) is lost for
  `p + 1 < 1297.66 + 185.38 j`; `NavierStokes.Experiments.Orders.selected_stage_lost_of_le`: in
  particular for `p ≤ 1296 + 185 j`.
* **construction** `NavierStokes.Experiments.Orders.selected_mean_lost`: `ε^(9/10)` (the order
  in `ε` of the class of the mean corrections) is lost for `p ≤ 1667`.
* **construction** `NavierStokes.Experiments.Orders.selected_baseOrder_lost`: `ε^(2 m)` (the
  model factor between the order `m` of the base expansion and the leading order) is lost for
  `p + 1 < 3707.6 m`. No ratio of terms of the expansion is estimated.
* **construction** `NavierStokes.Experiments.Orders.selected_slot_ratio_le`:
  `r₀ ε / c_i ≤ 2⁻¹⁴¹¹` at every pulse band, where `r₀` is the slot radius and `c_i` the time
  coefficient of the band (`1 / (T_g S) ≤ c_i`).

Three further statements of the experiment:

* **general lemma** `NavierStokes.Experiments.Orders.digits_le_iff`, `generation_le`,
  `le_generation`: for `a > 0`, `h ≥ 0`, `p ≥ 0` and `x ≥ 0`, `h x / 2 + a x² ≤ p` if and only if
  `x ≤ generation a h p`, and `√(p / a) - h / (4 a) ≤ generation a h p ≤ √(p / a)`. This is the
  algebra behind the "generation `k(p)`" of the experiment; it is not a statement about the
  pulses.
* **family** `NavierStokes.Experiments.Orders.residual_origin_le`: for every flow with the
  properties of Theorem 1.1 and `NavierStokesR3.RefinedProperties`, and every `δ > 0`: for
  `t < 1` close to `1` (how close depends on `δ` and on the flow) the norm of the residual at
  the origin, which is the force there, is at most `δ` times the norm of the time derivative of
  the velocity at the origin. This is a corollary of
  `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative`. It is a comparison
  of two norms, not a rounding statement.
* **family** `NavierStokes.Experiments.Orders.time_rounds_to_one`,
  `NavierStokes.Experiments.Orders.time_rounds_to_one_binary`: for every flow with
  `NavierStokesR3.RefinedProperties`, every time `t < 1` at which the velocity or the pressure
  is not zero somewhere rounds to `1`, for every round-to-nearest rule and radix-`β` format with
  `2^(-5 · 10⁶⁹) ≤ β^(-p) / 2`; in radix `2` for every precision `p ≤ 5 · 10⁶⁹ - 1`.

## Relations

* Uses, of `NavierStokes.Experiments.Margins`: `round_one_add_of_lt` (in `lost_of_nonneg`),
  `round_one_add_eq_iff` and `half_step_binary` (in `monomial_lost_iff`).
* Uses, of `NavierStokes.Robustness.Rounding`: `NavierStokes.Rounding.round_flx_one_add_mul`
  (in `lost`), `NavierStokes.Rounding.round_flx_one_add` (in `eventually_lost` and
  `time_rounds_to_one`) and `NavierStokes.Rounding.le_round_flx_one_add` (in `exists_kept`).
* Uses, of the older libraries: `NavierStokes.FirstBand.sqrt_epsilon_mul_le`,
  `NavierStokes.FirstBand.scale_lower_of_le` and `NavierStokes.FirstBand.M_lower_of_slots` (the
  two facts on the pulse bands), `NavierStokes.SlotRadius.radius_lt`, the field `rest` of
  `NavierStokesR3.RefinedProperties` and
  `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative`. Of this folder it
  uses `NavierStokes.Experiments.Thresholds.epsilon_eq` (`ε = 2^(-h n)`).
* `lost` contains `NavierStokes.PrecisionLaw.epsilon_lost` of `NavierStokes.Robustness.Precision`
  as the case `α = 1/2`, `b = 0`, and `selected_lost_binary` contains
  `NavierStokes.PrecisionLaw.selected_epsilon_lost_binary` (`bits (1/2) 0 = 926.9`, so
  `p ≤ 925`). The older theorems keep their own proofs; no theorem states the link.
* Inside the module: `lost_of_le` is `lost` with `bound_anti`; `lost_binary` is `lost_of_le` at
  `n₀ = firstBand` with `band_ge` and `bound_firstBand_le`; `selected_lost_binary` is
  `lost_binary` at the bands of the selected construction. `selected_wave_lost`,
  `selected_stage_lost`, `selected_mean_lost` and `selected_baseOrder_lost` are instances of
  `selected_lost_binary`, and `selected_stage_lost_of_le` is `selected_stage_lost` with the
  bound rounded down. `selected_slot_ratio_le` is `slot_ratio_le` at the bands of the selected
  construction, with `band_ge`, `bound_firstBand_le` and the bound for the slot radius.
  `time_rounds_to_one_binary` is the case of radix `2` of `time_rounds_to_one`. `generation_le`
  uses `digits_le_iff`.
* Used by `NavierStokes.Precision.Law`: `NavierStokes.Precision.WaveSize.waveRatio_eq_order`
  identifies its ratio with a multiple of `order (1/2) d`, and its bounds follow from
  `order_le`, `bound_anti`, `selected_band_ge` and `bound_firstBand_le`.
  `NavierStokes.Precision.Relations.order_lost_of_exp` is the quantitative form of
  `eventually_lost` for the order `1/2`, with an explicit condition on the band.
* Used by `NavierStokes.Precision.Demo`: `NavierStokes.Precision.Demo.order_le_ripple` is
  `order_le`, `bound_anti` and `selected_band_ge` for the monomial `ε^(1/2) S^(1/4)`.
* Used by `NavierStokes.Precision.Exponent` (`selected_band_ge`);
  `NavierStokes.Precision.Exponent.time_left_rounds_to_zero` is the companion of
  `time_rounds_to_one` for a format with a minimal exponent.
* `band_ge` is an instance of `NavierStokes.Precision.Depth.le_band`; an `example` of that
  module states it.

## What stays open

The statements about the pulse bands of the construction are sufficient conditions for loss. No
explicit precision that guarantees visibility at the first pulse band is proved: that band and
the exponent `h` are known from one side only (`band_ge`, `h ≤ 1/1000`). So a sentence such as
"with `p` bits the waves are carried at the first band, with `p - 811` bits to spare" is not a
theorem; `exists_kept` gives only the existence of a precision. The statements are about one
rounded addition of the exact real number `c · ε^α S^b` to `1` in FloatLib's rounding model; they
are not statements about a computation of the flow. The monomials are the orders of the classes
of the paper with the constant taken as one: the wave amplitude is a constant of the profile
times `ε^(1/2) S^(1/4)`, the library does not bound that constant by one (see the module
docstring of `NavierStokes.Robustness.Precision`), and the classes allow further powers of `S`
and physical scaling losses. `eventually_lost` covers every constant and every power of `S`, at
the price of an unspecified band. `selected_slot_ratio_le` is an inequality between numbers of
the construction; reading `c_i / ε` as the number of turns of the fast phase and the ratio as a
resolution requirement is the model of the experiment and is not formalized.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales and `ε = Q^h` (6.1). Section 7.3: the wave amplitude (7.29).
  Definition 9.4: the classes of the residual of stage `j`.
-/

noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open NavierStokes.Rounding

namespace NavierStokes.Experiments.Orders

variable {β : Numerics.Radix}

/-! ## The order of a term at a band -/

/-- A term of order `ε^α S^b` with constant one at band `n`: `ε = Q^h` is the small parameter of
the band (`Q = 2⁻ⁿ`) and `S = n²` its slow scale. -/
def order (α b h : ℝ) (n : ℕ) : ℝ :=
  ChartScales.epsilon h n ^ α * ChartScales.S n ^ b

/-- The comparison formula `(x⁴ - 1)^(-2α) x^(2b)`. It bounds `order α b h n` at `x = n` under the
hypotheses of `order_le`. -/
def bound (α b x : ℝ) : ℝ :=
  (x ^ 4 - 1) ^ (-(2 * α)) * x ^ (2 * b)

/-- `order α b h n` is not negative. -/
theorem order_nonneg (α b h : ℝ) (n : ℕ) : 0 ≤ order α b h n :=
  mul_nonneg (Real.rpow_nonneg (ChartScales.epsilon_pos h n).le _)
    (Real.rpow_nonneg (by unfold ChartScales.S; positivity) _)

/-- **The order of a term at a pulse band.** For every band `n` with `LargeBand h M u n`, every
`α ≥ 0` and every real `b`: `ε^α S^b ≤ (n⁴ - 1)^(-2α) n^(2b)`.

Why it matters: it bounds the monomial by a function of the band alone, without the exponent
`h`, of which only `0 < h ≤ 1/1000` is known. The counts of digits of this file come from it.
Proof idea: `√ε (n⁴ - 1) ≤ 1` at a band with `LargeBand`
(`NavierStokes.FirstBand.sqrt_epsilon_mul_le`) gives `ε ≤ (n⁴ - 1)⁻²`. Raise this to the power
`α ≥ 0` and multiply by `S^b = n^(2b)`. -/
theorem order_le {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) {α : ℝ}
    (hα : 0 ≤ α) (b : ℝ) : order α b h n ≤ bound α b n := by
  have hε := ChartScales.epsilon_pos h n
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn.four_le
  have hA : 0 < (n : ℝ) ^ 4 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num) h4 4]
  have hs := FirstBand.sqrt_epsilon_mul_le hn
  have hs0 := Real.sqrt_nonneg (ChartScales.epsilon h n)
  -- `√ε ≤ (n⁴ - 1)⁻¹`, hence `ε ≤ (n⁴ - 1)⁻²`.
  have hsle : Real.sqrt (ChartScales.epsilon h n) ≤ ((n : ℝ) ^ 4 - 1)⁻¹ := by
    rw [← one_div, le_div_iff₀ hA]
    exact hs
  have hεle : ChartScales.epsilon h n ≤ (((n : ℝ) ^ 4 - 1) ^ 2)⁻¹ := by
    calc
      ChartScales.epsilon h n = Real.sqrt (ChartScales.epsilon h n) ^ 2 :=
        (Real.sq_sqrt hε.le).symm
      _ ≤ (((n : ℝ) ^ 4 - 1)⁻¹) ^ 2 := pow_le_pow_left₀ hs0 hsle 2
      _ = (((n : ℝ) ^ 4 - 1) ^ 2)⁻¹ := (inv_pow _ 2)
  -- The power `α ≥ 0` of this inequality, and `S^b = n^(2b)`.
  have h1 : ChartScales.epsilon h n ^ α ≤ ((n : ℝ) ^ 4 - 1) ^ (-(2 * α)) := by
    calc
      ChartScales.epsilon h n ^ α ≤ ((((n : ℝ) ^ 4 - 1) ^ 2)⁻¹) ^ α :=
        Real.rpow_le_rpow hε.le hεle hα
      _ = ((n : ℝ) ^ 4 - 1) ^ (-(2 * α)) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hA.le,
          Real.rpow_neg hA.le]
        norm_num
  have h2 : ChartScales.S n ^ b = (n : ℝ) ^ (2 * b) := by
    unfold ChartScales.S
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  unfold order bound
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `bound α b x = (x⁴ / (x⁴ - 1))^(b/2) (x⁴ - 1)^(b/2 - 2α)` for `x > 1`. -/
theorem bound_eq {x : ℝ} (hx : 1 < x) (α b : ℝ) :
    bound α b x = (x ^ 4 / (x ^ 4 - 1)) ^ (b / 2) * (x ^ 4 - 1) ^ (b / 2 - 2 * α) := by
  have hx0 : 0 < x := by linarith
  have hA : 0 < x ^ 4 - 1 := by
    have := one_lt_pow₀ hx (n := 4) (by norm_num)
    linarith
  have h1 : (x ^ 4) ^ (b / 2) = x ^ (2 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
    ring_nf
  have h2 : (x ^ 4 - 1) ^ (b / 2 - 2 * α) =
      (x ^ 4 - 1) ^ (b / 2) * (x ^ 4 - 1) ^ (-(2 * α)) := by
    rw [← Real.rpow_add hA]
    ring_nf
  have h3 : 0 < (x ^ 4 - 1) ^ (b / 2) := Real.rpow_pos_of_pos hA _
  rw [bound, Real.div_rpow (by positivity) hA.le, h1, h2]
  field_simp

/-- **The bound decreases with the band.** For `0 ≤ b ≤ 4 α` the function
`x ↦ (x⁴ - 1)^(-2α) x^(2b)` is antitone on `(1, ∞)`.

Why it matters: a lower bound for the band is then enough: the bound at a lower bound of the
band is a bound at the band (`lost_of_le`).
Proof idea: the bound is `(x⁴ / (x⁴ - 1))^(b/2) (x⁴ - 1)^(b/2 - 2α)` (`bound_eq`). The first
factor decreases in `x`, and the second has a nonpositive exponent. -/
theorem bound_anti {α b x y : ℝ} (hb : 0 ≤ b) (hbα : b ≤ 4 * α) (hx : 1 < x) (hxy : x ≤ y) :
    bound α b y ≤ bound α b x := by
  have hy : 1 < y := hx.trans_le hxy
  have hx4 : 1 < x ^ 4 := one_lt_pow₀ hx (by norm_num)
  have hxy4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by linarith) hxy 4
  have hA : 0 < x ^ 4 - 1 := by linarith
  have hB : 0 < y ^ 4 - 1 := by linarith
  rw [bound_eq hx, bound_eq hy]
  have h1 : y ^ 4 / (y ^ 4 - 1) ≤ x ^ 4 / (x ^ 4 - 1) := by
    rw [div_le_div_iff₀ hB hA]
    nlinarith
  have h2 : (y ^ 4 / (y ^ 4 - 1)) ^ (b / 2) ≤ (x ^ 4 / (x ^ 4 - 1)) ^ (b / 2) :=
    Real.rpow_le_rpow (by positivity) h1 (by linarith)
  have h3 : (y ^ 4 - 1) ^ (b / 2 - 2 * α) ≤ (x ^ 4 - 1) ^ (b / 2 - 2 * α) :=
    Real.rpow_le_rpow_of_nonpos hA (by linarith) (by linarith)
  exact mul_le_mul h2 h3 (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg (by positivity) _)

/-! ## The rounding law for all orders -/

/-- **A term of order `ε^α S^b` is lost next to one.** For every radix `β`, every precision
`p ≥ 1` (unbounded exponents) and every round-to-nearest rule: at a band `n` with
`LargeBand h M u n`, for `α ≥ 0` and real `b`, if `(n⁴ - 1)^(-2α) n^(2b) < β^(-p) / 2`, then
`1 + c ε^α S^b` rounds to `1` for every real `c` with `|c| ≤ 1`.

Why it matters: it is the rounding law for a term of every order `ε^α S^b`, in every radix and
every precision, with a hypothesis on the band alone.
Proof idea: `order_le`, and a summand of absolute value below `β^(-p) / 2` is absorbed next to
one (`NavierStokes.Rounding.round_flx_one_add_mul`). -/
theorem lost (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h M u : ℝ} {n : ℕ}
    (hn : BasePhaseGeometry.LargeBand h M u n) {α : ℝ} (hα : 0 ≤ α) {b : ℝ}
    (hprec : bound α b n < bpow β (-p) / 2) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * order α b h n) = 1 :=
  round_flx_one_add_mul p hp rnd hc (order_nonneg α b h n) ((order_le hn hα b).trans_lt hprec)

/-- **The rounding law for nonnegative multiples.** In the setting of `lost`, for the multiples
`c ε^α S^b` with `0 ≤ c ≤ 1` the weaker hypothesis `(n⁴ - 1)^(-2α) n^(2b) < β^(1-p) / 2` is enough:
above `1` the numbers of the format are `β^(1-p)` apart, below `1` they are `β^(-p)` apart.

Why it matters: for a term with a nonnegative coefficient the threshold is larger by the factor
`β`, that is by one digit.
Proof idea: `order_le` and the sharp absorption above one
(`NavierStokes.Experiments.Margins.round_one_add_of_lt`). -/
theorem lost_of_nonneg (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h M u : ℝ}
    {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) {α : ℝ} (hα : 0 ≤ α) {b : ℝ}
    (hprec : bound α b n < bpow β (1 - p) / 2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * order α b h n) = 1 :=
  Margins.round_one_add_of_lt p hp rnd (mul_nonneg hc0 (order_nonneg α b h n))
    (lt_of_le_of_lt ((mul_le_of_le_one_left (order_nonneg α b h n) hc1).trans (order_le hn hα b))
      hprec)

/-- `ε^α = 2^(-α h n)` at band `n`, for all real `h` and `α`. -/
theorem epsilon_rpow_eq (h α : ℝ) (n : ℕ) :
    ChartScales.epsilon h n ^ α = (2 : ℝ) ^ (-(α * h * n)) := by
  rw [Thresholds.epsilon_eq, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **The exact law for the monomial `ε^α`.** In radix `2` with `p ≥ 1` digits (unbounded
exponents) and every round-to-nearest rule, for all real `h`, `α` and every band `n` with
`α h n ≠ p`: `1 + ε^α` rounds to `1` if and only if `p < α h n`. So the monomial `ε^α`, with
constant one, changes the rounded sum at band `n` exactly while `α h n < p`. No condition on the
band is needed: `ε^α = 2^(-α h n)`.

Why it matters: this is the rule of the thought experiment as an exact statement. The monomial
of order `ε^α` changes the rounded sum at band `n` exactly in the precisions `p > α h n`, so for
`α h > 0` the number of binary digits that it needs grows linearly with the band.
Proof idea: `ε^α = 2^(-α h n)` (`epsilon_rpow_eq`), and the sharp law next to one
(`NavierStokes.Experiments.Margins.round_one_add_eq_iff`) with half the grid step `2^(-p)`. The
hypothesis `α h n ≠ p` excludes the midpoint. -/
@[answers precision : family]
theorem monomial_lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h α : ℝ}
    (n : ℕ) (hne : α * h * n ≠ p) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + ChartScales.epsilon h n ^ α) = 1 ↔ (p : ℝ) < α * h * n := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hp' : (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  have hx : (2 : ℝ) ^ (-(α * h * n)) ≠ bpow Numerics.binaryRadix (1 - p) / 2 := by
    rw [Margins.half_step_binary, hp']
    intro heq
    have h1 := (Real.rpow_le_rpow_left_iff h2).1 heq.le
    have h3 := (Real.rpow_le_rpow_left_iff h2).1 heq.ge
    exact hne (by linarith)
  rw [epsilon_rpow_eq, Margins.round_one_add_eq_iff p hp rnd (Real.rpow_nonneg (by norm_num) _) hx,
    Margins.half_step_binary, hp', Real.rpow_lt_rpow_left_iff h2]
  constructor <;> intro H <;> linarith

/-- **The rounding law from a lower bound of the band.** In the setting of `lost`, for
`0 ≤ b ≤ 4 α`: if the band satisfies `n ≥ n₀ > 1` and
`(n₀⁴ - 1)^(-2α) n₀^(2b) < β^(-p) / 2`, then `1 + c ε^α S^b` rounds to `1` for every `|c| ≤ 1`.

Why it matters: the hypothesis is checked at a lower bound of the band, and a lower bound is
what is known for the pulse bands (`band_ge`).
Proof idea: `lost`, and the bound decreases with the band (`bound_anti`). -/
theorem lost_of_le (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h M u : ℝ}
    {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) {α b : ℝ} (hb : 0 ≤ b)
    (hbα : b ≤ 4 * α) {n₀ : ℝ} (h1 : 1 < n₀) (hle : n₀ ≤ n)
    (hprec : bound α b n₀ < bpow β (-p) / 2) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * order α b h n) = 1 :=
  lost p hp rnd hn (by linarith) ((bound_anti hb hbα h1 hle).trans_lt hprec) hc

/-- `bound α b x ≥ 0` for `x ≥ 1`. -/
theorem bound_nonneg {α b x : ℝ} (hx : 1 ≤ x) : 0 ≤ bound α b x :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 (one_le_pow₀ hx)) _)
    (Real.rpow_nonneg (by linarith) _)

/-- **The slot radius against the time coefficient.** For a band `n` with `LargeBand h M u n`,
`h ≥ 0` and every `r ≥ 0`: `r ε / c_i ≤ T_g r (n⁴ - 1)⁻² n²`, where `c_i` is the time coefficient
of the band, which satisfies `1 / (T_g S) ≤ c_i`.

Why it matters: the thought experiment reads `r ε / c_i` as the slot radius against the turns
of the fast phase. Here the number is bounded by the comparison formula of the order `ε S`;
the reading is not part of the statement.
Proof idea: `1 / c_i ≤ T_g S` and `order_le` for `α = b = 1`. -/
theorem slot_ratio_le {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n)
    (hh : 0 ≤ h) {r : ℝ} (hr : 0 ≤ r) :
    r * ChartScales.epsilon h n / ChartScales.timeCoefficient h n ≤
      ChartScales.Tg * r * bound 1 1 n := by
  have hε := ChartScales.epsilon_pos h n
  have hinv := ChartScales.timeCoefficient_inv_upper h hh hn.four_le
  have h1 := order_le hn (α := 1) zero_le_one 1
  unfold order at h1
  rw [Real.rpow_one, Real.rpow_one] at h1
  have hTg : 0 ≤ ChartScales.Tg * r := mul_nonneg ChartScales.Tg_pos.le hr
  calc
    r * ChartScales.epsilon h n / ChartScales.timeCoefficient h n
        = r * ChartScales.epsilon h n * (ChartScales.timeCoefficient h n)⁻¹ :=
      div_eq_mul_inv _ _
    _ ≤ r * ChartScales.epsilon h n * (ChartScales.Tg * ChartScales.S n) :=
      mul_le_mul_of_nonneg_left hinv (mul_nonneg hr hε.le)
    _ = ChartScales.Tg * r * (ChartScales.epsilon h n * ChartScales.S n) := by ring
    _ ≤ ChartScales.Tg * r * bound 1 1 n := mul_le_mul_of_nonneg_left h1 hTg

/-- **No finite precision keeps a term of positive order at all bands.** For `h > 0`, `α > 0`,
every real `b` and every real `K`, in every radix `β`, every precision `p ≥ 1` (unbounded
exponents) and every round-to-nearest rule: for all bands `n` from some band on,
`1 + c ε^α S^b` rounds to `1` for every real `c` with `|c| ≤ K`. The band from which this holds
depends on all the parameters and is not computed.

Why it matters: no finite precision keeps a term of positive order in `ε` at all bands,
whatever the constant of the term and its power of `S`: in every precision the rounded sum
loses the term from some band on.
Proof idea: for `α > 0` the monomial `ε^α S^b` tends to zero along the bands. So from some band
on `K` times the monomial is below `β^(-p) / 2`, and such a summand is absorbed next to one
(`NavierStokes.Rounding.round_flx_one_add`). -/
@[answers precision : lemma]
theorem eventually_lost (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h α : ℝ}
    (hh : 0 < h) (hα : 0 < α) (b K : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : ℝ, |c| ≤ K →
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * order α b h n) = 1 := by
  have hK : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hδ : 0 < bpow β (-p) / 2 / max K 1 := div_pos (half_pos (bpow.pos β (-p))) hK
  filter_upwards [ChartScales.eventually_slow_power_epsilon_lt h hh b α _ hα hδ] with n hn c hc
  refine round_flx_one_add p hp rnd ?_
  have hord : order α b h n < bpow β (-p) / 2 / max K 1 := by
    unfold order
    rwa [mul_comm]
  have hc' : |c| ≤ max K 1 := hc.trans (le_max_left K 1)
  rw [abs_mul, abs_of_nonneg (order_nonneg α b h n)]
  calc
    |c| * order α b h n ≤ max K 1 * order α b h n :=
      mul_le_mul_of_nonneg_right hc' (order_nonneg α b h n)
    _ < max K 1 * (bpow β (-p) / 2 / max K 1) := mul_lt_mul_of_pos_left hord hK
    _ = bpow β (-p) / 2 := by field_simp

/-- **Every positive term changes the sum at high precision.** For every `x > 0`, every radix and
every monotone rounding rule that fixes the integers, there is a precision `p₀ ≥ 1` such that for
every precision `p ≥ p₀` (unbounded exponents) `1 + x` rounds to at least `1 + β^(1-p)`.

Why it matters: it is the converse direction: every fixed positive term changes the sum at
high precision. It gives the existence of a precision only, and no number for a term of the
construction.
Proof idea: for large `p` the grid step `β^(1-p)` above one is at most `x`, and a summand of at
least one step changes the rounded sum (`NavierStokes.Rounding.le_round_flx_one_add`). -/
theorem exists_kept (rnd : ℝ → ℤ) [ValidRnd rnd] {x : ℝ} (hx : 0 < x) :
    ∃ p₀ : ℤ, 0 < p₀ ∧ ∀ (p : ℤ) (hp : 0 < p), p₀ ≤ p →
      1 + bpow β (1 - p) ≤ @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + x) := by
  have hL : 0 < Real.log β.toReal := Real.log_pos (Numerics.Radix.gt_one β)
  refine ⟨max 1 ⌈1 - Real.log x / Real.log β.toReal⌉, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun p hp hle ↦ le_round_flx_one_add p hp rnd ?_⟩
  have hp' : 1 - Real.log x / Real.log β.toReal ≤ p :=
    (Int.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hle)
  rw [bpow_eq_exp, ← Real.exp_log hx, Real.exp_le_exp]
  have h1 : Real.log x / Real.log β.toReal * Real.log β.toReal = Real.log x := by
    field_simp
  push_cast
  nlinarith

/-! ## The first pulse band -/

/-- A lower bound for the pulse bands of the selected construction: `5708 · 10⁶⁶`. It is not the
first pulse band, which is not computed. -/
def firstBand : ℕ := 5708 * 10 ^ 66

/-- **The first-band number.** For `M ≥ 4,557,000` and every band `n` with `LargeBand h M u n`,
`5708 · 10⁶⁶ ≤ n`, for all real `h` and `u`. The inequality used is
`4 · 2134 · phaseConstant 4557000 ≤ n²` (`FirstBand.scale_lower_of_le`), whose left side forces
`n ≥ 5.7087… · 10⁶⁹`.

Why it matters: this is the lower bound for the pulse bands from which the counts of digits of
this file are computed. The first pulse band itself is not computed.
Proof idea: if `n` were below `5708 · 10⁶⁶`, then `n²` would be at most the square of
`5708 · 10⁶⁶ - 1`, which is below `4 · 2134 · phaseConstant 4557000`. -/
@[answers precision : family]
theorem band_ge {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n)
    (hM : 4557000 ≤ M) : firstBand ≤ n := by
  have hS := FirstBand.scale_lower_of_le hn (M₀ := 4557000) (s₀ := 2134) (by norm_num)
    (by norm_num) hM
  by_contra hlt
  have h1 : n + 1 ≤ firstBand := Nat.succ_le_of_lt (not_le.1 hlt)
  have h2 : (n : ℝ) ≤ (firstBand : ℝ) - 1 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ firstBand := Nat.cast_le.2 h1
    push_cast at this
    linarith
  have h3 : (n : ℝ) ^ 2 ≤ ((firstBand : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) h2 2
  have h4 : ((firstBand : ℝ) - 1) ^ 2 <
      4 * 2134 * (512 * BasePhaseGeometry.frequencyBound 4557000 ^ 3 +
        256 * BasePhaseGeometry.frequencyBound 4557000 ^ 4) := by
    norm_num [firstBand, BasePhaseGeometry.frequencyBound]
  linarith

section Selected

open CorrectionInitialization

/-- **The pulse bands of the selected construction.** Every band `n` from the band threshold of
the prepared geometry `(SelectedPrimary.choice B N0).prepared` on has `5708 · 10⁶⁶ ≤ n`. Every label
of the selected construction has such a band.

Why it matters: the hypothesis `M ≥ 4,557,000` of `band_ge` holds for the selected
construction, so the number is a lower bound for its pulse bands.
Proof idea: `band_ge` with `NavierStokes.FirstBand.M_lower_of_slots`. -/
theorem selected_band_ge (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) : firstBand ≤ n :=
  band_ge ((SelectedPrimary.choice B N0).prepared.large n hn)
    (FirstBand.M_lower_of_slots SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots
      (SelectedPrimary.choice B N0).prepared)

end Selected

/-! ## Binary digits at the first band -/

/-- `2^926.9 ≤ firstBand⁴ - 1`. -/
private theorem two_rpow_le : (2 : ℝ) ^ (9269 / 10 : ℝ) ≤ (firstBand : ℝ) ^ 4 - 1 := by
  have hnat : 2 ^ 9269 ≤ (firstBand ^ 4 - 1) ^ 10 := by decide +kernel
  have hpos : 0 < firstBand ^ 4 := by unfold firstBand; positivity
  have hcast : ((firstBand ^ 4 - 1 : ℕ) : ℝ) = (firstBand : ℝ) ^ 4 - 1 := by
    rw [Nat.cast_pred hpos, Nat.cast_pow]
  have hA : (0 : ℝ) ≤ (firstBand : ℝ) ^ 4 - 1 := by
    rw [← hcast]
    exact Nat.cast_nonneg _
  have hreal : (2 : ℝ) ^ (9269 : ℕ) ≤ ((firstBand : ℝ) ^ 4 - 1) ^ (10 : ℕ) := by
    rw [← hcast]
    exact_mod_cast hnat
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hA ?_
  have h1 : ((2 : ℝ) ^ (9269 / 10 : ℝ)) ^ (10 : ℕ) = (2 : ℝ) ^ (9269 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    norm_num
  rw [h1]
  exact hreal

/-- `firstBand ≤ 2^231.73`. -/
private theorem firstBand_le : (firstBand : ℝ) ≤ (2 : ℝ) ^ (23173 / 100 : ℝ) := by
  have hnat : firstBand ^ 100 ≤ 2 ^ 23173 := by decide +kernel
  have hreal : (firstBand : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (23173 : ℕ) := by exact_mod_cast hnat
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
  have h1 : ((2 : ℝ) ^ (23173 / 100 : ℝ)) ^ (100 : ℕ) = (2 : ℝ) ^ (23173 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    norm_num
  rw [h1]
  exact hreal

/-- `1 < firstBand` as a real number. -/
private theorem one_lt_firstBand : (1 : ℝ) < firstBand := by
  have h : 1 < firstBand := by decide +kernel
  exact_mod_cast h

/-- `bits α b = 2 α · 926.9 - 2 b · 231.73`. For `α, b ≥ 0` it is a lower bound for the negative
binary logarithm of `bound α b firstBand` (`bound_firstBand_le`), because
`2^926.9 ≤ firstBand⁴ - 1` and `firstBand ≤ 2^231.73`. The number `firstBand` is a lower bound
for the pulse bands, not an identified pulse band. -/
def bits (α b : ℝ) : ℝ := 2 * α * (9269 / 10) - 2 * b * (23173 / 100)

/-- **The bound at the first band in binary digits.** For `α ≥ 0` and `b ≥ 0`,
`(firstBand⁴ - 1)^(-2α) firstBand^(2b) ≤ 2^(-bits α b)`.

Why it matters: it turns the bound at the lower bound of the pulse bands into a number of
binary digits, `bits α b`.
Proof idea: `2^926.9 ≤ firstBand⁴ - 1` and `firstBand ≤ 2^231.73`. Both are comparisons of
natural numbers, after raising to the powers `10` and `100`, and the kernel decides them. -/
theorem bound_firstBand_le {α b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) :
    bound α b firstBand ≤ (2 : ℝ) ^ (-bits α b) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hW : (0 : ℝ) < (2 : ℝ) ^ (9269 / 10 : ℝ) := Real.rpow_pos_of_pos h2 _
  have h1 : ((firstBand : ℝ) ^ 4 - 1) ^ (-(2 * α)) ≤ ((2 : ℝ) ^ (9269 / 10 : ℝ)) ^ (-(2 * α)) :=
    Real.rpow_le_rpow_of_nonpos hW two_rpow_le (by linarith)
  have h3 : (firstBand : ℝ) ^ (2 * b) ≤ ((2 : ℝ) ^ (23173 / 100 : ℝ)) ^ (2 * b) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) firstBand_le (by linarith)
  have h4 : ((2 : ℝ) ^ (9269 / 10 : ℝ)) ^ (-(2 * α)) * ((2 : ℝ) ^ (23173 / 100 : ℝ)) ^ (2 * b) =
      (2 : ℝ) ^ (-bits α b) := by
    rw [← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
    congr 1
    unfold bits
    ring
  rw [← h4]
  exact mul_le_mul h1 h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hW.le _)

/-- **The rounding law in radix 2.** For every precision `p ≥ 1` (unbounded exponents) and every
round-to-nearest rule: at a band `n` with `LargeBand h M u n` and `M ≥ 4,557,000`, for
`0 ≤ b ≤ 4 α`, if `p + 1 < bits α b`, then `1 + c ε^α S^b` rounds to `1` for every real `c` with
`|c| ≤ 1`.

Why it matters: in radix two the law is a count of digits: a term of order `ε^α S^b` with a
constant of absolute value at most one is lost at every such band in the precisions
`p < bits α b - 1`.
Proof idea: `lost_of_le` at the lower bound `firstBand` of the band (`band_ge`), where the
bound is at most `2^(-bits α b)` (`bound_firstBand_le`). -/
theorem lost_binary (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h M u : ℝ}
    {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) (hM : 4557000 ≤ M) {α b : ℝ}
    (hb : 0 ≤ b) (hbα : b ≤ 4 * α) (hprec : (p : ℝ) + 1 < bits α b) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order α b h n) = 1 := by
  have hle : (firstBand : ℝ) ≤ n := Nat.cast_le.2 (band_ge hn hM)
  refine lost_of_le p hp rnd hn hb hbα one_lt_firstBand hle ?_ hc
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ (-bits α b) < (2 : ℝ) ^ (-((p : ℝ) + 1)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hsplit : (2 : ℝ) ^ (-((p : ℝ) + 1)) = (2 : ℝ) ^ (-p) / 2 := by
    rw [neg_add, Real.rpow_add h2, Real.rpow_neg_one, ← Int.cast_neg, Real.rpow_intCast]
    ring
  rw [bpow_binaryRadix, ← hsplit]
  exact (bound_firstBand_le (by linarith) hb).trans_lt hpow

/-- **The rounding law in radix 2 for nonnegative multiples.** In the setting of `lost_binary`,
for `0 ≤ c ≤ 1` the hypothesis `p < bits α b` is enough.

Why it matters: for a nonnegative coefficient the term is lost in one more digit.
Proof idea: `lost_of_nonneg` with `bound_anti`, `band_ge` and `bound_firstBand_le`. -/
theorem lost_binary_of_nonneg (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) (hM : 4557000 ≤ M)
    {α b : ℝ} (hb : 0 ≤ b) (hbα : b ≤ 4 * α) (hprec : (p : ℝ) < bits α b) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order α b h n) = 1 := by
  have hle : (firstBand : ℝ) ≤ n := Nat.cast_le.2 (band_ge hn hM)
  have hα : 0 ≤ α := by linarith
  refine lost_of_nonneg p hp rnd hn hα ?_ hc0 hc1
  have hpow : (2 : ℝ) ^ (-bits α b) < (2 : ℝ) ^ (-(p : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hp' : (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  rw [Margins.half_step_binary, hp']
  exact ((bound_anti hb hbα one_lt_firstBand hle).trans (bound_firstBand_le hα hb)).trans_lt hpow

section SelectedBinary

open CorrectionInitialization

variable (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (B N0 : ℕ) {n : ℕ}

/-- **The rounding law at the pulse bands of the selected construction, radix 2.** For every
precision `p ≥ 1` (unbounded exponents), every round-to-nearest rule and every band `n` from the
band threshold of the selected construction on: for `0 ≤ b ≤ 4 α`, if `p + 1 < bits α b`, then
`1 + c ε^α S^b` rounds to `1` for every real `c` with `|c| ≤ 1`.

Why it matters: the law holds at every pulse band of the selected construction. The numbers of
the thought experiment are its instances.
Proof idea: `lost_binary` with `NavierStokes.FirstBand.M_lower_of_slots`, which gives
`M ≥ 4,557,000` for the selected construction. -/
theorem selected_lost_binary (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {α b : ℝ}
    (hb : 0 ≤ b) (hbα : b ≤ 4 * α) (hprec : (p : ℝ) + 1 < bits α b) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order α b SelectedPrimary.h n) = 1 :=
  lost_binary p hp rnd ((SelectedPrimary.choice B N0).prepared.large n hn)
    (FirstBand.M_lower_of_slots SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots
      (SelectedPrimary.choice B N0).prepared) hb hbα hprec hc

/-- **The monomial of the order of the wave amplitude.** In radix `2`, for every precision
`1 ≤ p ≤ 810`, every round-to-nearest rule and every pulse band of the selected construction,
`1 + c ε^(1/2) S^(1/4)` rounds to `1` for every `|c| ≤ 1`: `bits (1/2) (1/4) = 811.035`. The wave
amplitude is a constant of the profile times `ε^(1/2) S^(1/4)`; the statement is about the
monomial and does not bound the amplitude.

Why it matters: this is the number of the thought experiment for the waves beside the vortex.
With up to 810 binary digits a term of the order of the wave amplitude, with a constant of
absolute value at most one, does not change a sum next to one at any pulse band.
Proof idea: `selected_lost_binary` with `α = 1/2` and `b = 1/4`: `p + 1 ≤ 811 < 811.035`. -/
@[answers precision : construction]
theorem selected_wave_lost (hp810 : p ≤ 810)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order (1 / 2) (1 / 4) SelectedPrimary.h n) = 1 := by
  refine selected_lost_binary p hp rnd B N0 hn (by norm_num) (by norm_num) ?_ hc
  have h : (p : ℝ) ≤ 810 := by exact_mod_cast hp810
  unfold bits
  norm_num
  linarith

/-- **The order of the wave amplitude, nonnegative multiples.** In radix `2`, for every precision
`p ≤ 811`, every round-to-nearest rule and every pulse band of the selected construction,
`1 + c ε^(1/2) S^(1/4)` rounds to `1` for every `0 ≤ c ≤ 1`.

Why it matters: for a nonnegative coefficient the count is 811 digits, one more than in
`selected_wave_lost`.
Proof idea: `lost_binary_of_nonneg` with `α = 1/2` and `b = 1/4`: `p ≤ 811 < 811.035`. -/
theorem selected_wave_lost_of_nonneg (hp811 : p ≤ 811)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order (1 / 2) (1 / 4) SelectedPrimary.h n) = 1 := by
  refine lost_binary_of_nonneg p hp rnd ((SelectedPrimary.choice B N0).prepared.large n hn)
    (FirstBand.M_lower_of_slots SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots
      (SelectedPrimary.choice B N0).prepared) (by norm_num) (by norm_num) ?_ hc0 hc1
  have h : (p : ℝ) ≤ 811 := by exact_mod_cast hp811
  unfold bits
  norm_num
  linarith

/-- **The monomial of the order of stage `j`.** In radix `2`, for every stage `j`, every integer
precision `p ≥ 1` with `p + 1 < 1297.66 + 185.38 j`, every round-to-nearest rule and every pulse
band of the selected construction, `1 + c ε^((7 + j)/10)` rounds to `1` for every `|c| ≤ 1`. The
exponent `(7 + j)/10 = 1/2 + 1/5 + j/10` is the order in `ε` of the class of the residual of
stage `j`; the statement is about the monomial and does not bound that residual.

Why it matters: the precision below which a term of the order of stage `j` is lost grows by
about 185 binary digits with each stage.
Proof idea: `selected_lost_binary` with `α = (7 + j)/10` and `b = 0`:
`bits ((7 + j)/10) 0 = 1297.66 + 185.38 j`. -/
theorem selected_stage_lost (j : ℕ) (hpj : (p : ℝ) + 1 < 64883 / 50 + 9269 / 50 * j)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order ((7 + j) / 10) 0 SelectedPrimary.h n) = 1 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine selected_lost_binary p hp rnd B N0 hn le_rfl (by linarith) ?_ hc
  unfold bits
  linarith

/-- **The monomial of the order of stage `j`, integer form.** In radix `2`, for every stage `j`,
every precision `1 ≤ p ≤ 1296 + 185 j` (unbounded exponents), every round-to-nearest rule and every
pulse band of the selected construction, `1 + c ε^((7 + j)/10)` rounds to `1` for every `|c| ≤ 1`.
This is `selected_stage_lost` with the bound `1297.66 + 185.38 j` rounded down; the statement is
about the monomial and does not bound the residual of stage `j`.

Why it matters: it gives the count of the thought experiment with integers: a term of the order
of stage `j` is lost up to `1296 + 185 j` binary digits at every pulse band.
Proof idea: `selected_stage_lost`: `p + 1 ≤ 1297 + 185 j < 1297.66 + 185.38 j`. -/
@[answers precision : construction]
theorem selected_stage_lost_of_le (j : ℕ) (hpj : p ≤ 1296 + 185 * j)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order ((7 + j) / 10) 0 SelectedPrimary.h n) = 1 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h : (p : ℝ) ≤ 1296 + 185 * j := by exact_mod_cast hpj
  exact selected_stage_lost p hp rnd B N0 j (by linarith) hn hc

/-- **The monomial of the order of the mean corrections.** In radix `2`, for every precision
`1 ≤ p ≤ 1667`, every round-to-nearest rule and every pulse band of the selected construction,
`1 + c ε^(9/10)` rounds to `1` for every `|c| ≤ 1`: `bits (9/10) 0 = 1668.42`. The exponent `9/10`
is the order in `ε` of the class of the mean corrections; the statement is about the monomial.

Why it matters: a term of the order of the mean corrections, with a constant of absolute value
at most one, is lost next to one up to 1667 binary digits at every pulse band.
Proof idea: `selected_lost_binary` with `α = 9/10` and `b = 0`: `p + 1 ≤ 1668 < 1668.42`. -/
@[answers precision : construction]
theorem selected_mean_lost (hp1667 : p ≤ 1667)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order (9 / 10) 0 SelectedPrimary.h n) = 1 := by
  refine selected_lost_binary p hp rnd B N0 hn le_rfl (by norm_num) ?_ hc
  have h : (p : ℝ) ≤ 1667 := by exact_mod_cast hp1667
  unfold bits
  norm_num
  linarith

/-- **The monomial of the orders of the base expansion.** In radix `2`, for every natural `m`,
every integer precision `p ≥ 1` with `p + 1 < 3707.6 m`, every round-to-nearest rule and every
pulse band of the selected construction, `1 + c ε^(2 m)` rounds to `1` for every `|c| ≤ 1`. The
monomial `ε^(2 m)` models the relative order of the term `m` of the base expansion; the statement
contains no coefficient of the expansion.

Why it matters: the precision below which the model factor of the order `m` of the base
expansion is lost grows by about 3707 binary digits with each order.
Proof idea: `selected_lost_binary` with `α = 2 m` and `b = 0`: `bits (2 m) 0 = 3707.6 m`. -/
@[answers precision : construction]
theorem selected_baseOrder_lost (m : ℕ) (hpm : (p : ℝ) + 1 < 18538 / 5 * m)
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * order (2 * m) 0 SelectedPrimary.h n) = 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine selected_lost_binary p hp rnd B N0 hn le_rfl (by linarith) ?_ hc
  unfold bits
  linarith

/-- **The slot radius against the time coefficient, selected construction.** At every band `n`
from the band threshold of the selected construction on, `r₀ ε / c_i ≤ 2⁻¹⁴¹¹`: `r₀` is the slot
radius, `ε = Q^h` and `c_i = ChartScales.timeCoefficient h n`, for which `1 / (T_g S) ≤ c_i`. In
the experiment `c_i / ε` counts the turns of the fast phase; that reading is not part of the
statement.

Why it matters: the number that the thought experiment reads as a resolution requirement for
the slots is below `2⁻¹⁴¹¹` at every pulse band of the selected construction.
Proof idea: `slot_ratio_le`, `n ≥ firstBand` and `T_g r₀ ≤ 6 · 10⁻⁷` (`SlotRadius.radius_lt`):
`6 · 10⁻⁷ ≤ 2^(-20.66)` and `bound 1 1 n ≤ 2^(-1390.34)`. -/
theorem selected_slot_ratio_le (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) :
    SelectedPrimary.slots.radius * ChartScales.epsilon SelectedPrimary.h n /
      ChartScales.timeCoefficient SelectedPrimary.h n ≤ (2 : ℝ) ^ (-1411 : ℤ) := by
  have hlarge := (SelectedPrimary.choice B N0).prepared.large n hn
  have hh := SelectedPrimary.outgoing.data.h_pos.le
  have hM := FirstBand.M_lower_of_slots hh SelectedPrimary.slots
    (SelectedPrimary.choice B N0).prepared
  have hr0 := SelectedPrimary.slots.radius_pos
  have hle : (firstBand : ℝ) ≤ n := Nat.cast_le.2 (band_ge hlarge hM)
  -- `T_g r₀ ≤ 6 · 10⁻⁷`
  have hs : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hr := SlotRadius.radius_lt hh SelectedPrimary.slots
  have hTg : ChartScales.Tg = 4 + Real.sqrt 2 := rfl
  have hTr : ChartScales.Tg * SelectedPrimary.slots.radius ≤ 6 / 10 ^ 7 := by
    have hD : 0 < 17503776 * (16 - 8 * Real.sqrt 2) := by nlinarith
    have h1 : SelectedPrimary.slots.radius * (17503776 * (16 - 8 * Real.sqrt 2)) < 9 := by
      rwa [lt_div_iff₀ hD] at hr
    rw [hTg]
    nlinarith
  -- `6 · 10⁻⁷ ≤ 2^(-20.66)`
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h6 : (6 / 10 ^ 7 : ℝ) ≤ (2 : ℝ) ^ (-(2066 / 100) : ℝ) := by
    have hnat : 6 ^ 100 * 2 ^ 2066 ≤ 10 ^ 700 := by decide +kernel
    have hreal : (6 : ℝ) ^ (100 : ℕ) * (2 : ℝ) ^ (2066 : ℕ) ≤ (10 : ℝ) ^ (700 : ℕ) := by
      exact_mod_cast hnat
    refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (Real.rpow_nonneg h2.le _) ?_
    have h1 : ((2 : ℝ) ^ (-(2066 / 100) : ℝ)) ^ (100 : ℕ) = ((2 : ℝ) ^ (2066 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_natCast,
        ← Real.rpow_neg h2.le]
      congr 1
      norm_num
    rw [h1, div_pow, ← pow_mul, div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    calc
      (2 : ℝ) ^ (2066 : ℕ) * (6 : ℝ) ^ (100 : ℕ) = (6 : ℝ) ^ (100 : ℕ) * (2 : ℝ) ^ (2066 : ℕ) :=
        mul_comm _ _
      _ ≤ (10 : ℝ) ^ (700 : ℕ) := hreal
      _ = (10 : ℝ) ^ (7 * 100) := by norm_num
  -- `bound 1 1 n ≤ 2^(-1390.34)`
  have hb : bound 1 1 (n : ℝ) ≤ (2 : ℝ) ^ (-(139034 / 100) : ℝ) := by
    have h3 := bound_anti (α := 1) (b := 1) zero_le_one (by norm_num) one_lt_firstBand hle
    have h4 := bound_firstBand_le (α := 1) (b := 1) zero_le_one zero_le_one
    have h5 : -bits 1 1 = -(139034 / 100 : ℝ) := by
      unfold bits
      norm_num
    rw [h5] at h4
    exact h3.trans h4
  calc
    SelectedPrimary.slots.radius * ChartScales.epsilon SelectedPrimary.h n /
        ChartScales.timeCoefficient SelectedPrimary.h n
        ≤ ChartScales.Tg * SelectedPrimary.slots.radius * bound 1 1 (n : ℝ) :=
      slot_ratio_le hlarge hh hr0.le
    _ ≤ (2 : ℝ) ^ (-(2066 / 100) : ℝ) * (2 : ℝ) ^ (-(139034 / 100) : ℝ) :=
        mul_le_mul (hTr.trans h6) hb (bound_nonneg (one_lt_firstBand.le.trans hle))
          (Real.rpow_nonneg h2.le _)
    _ = (2 : ℝ) ^ (-1411 : ℤ) := by
        rw [← Real.rpow_add h2, ← Real.rpow_intCast]
        congr 1
        norm_num

end SelectedBinary

/-! ## A quadratic number of digits -/

/-- The number `(√(h² + 16 a p) - h) / (4 a)`. For `a > 0` and `h, p ≥ 0` it is the nonnegative
root of `h x / 2 + a x² = p` (`digits_le_iff`). -/
def generation (a h p : ℝ) : ℝ := (Real.sqrt (h ^ 2 + 16 * a * p) - h) / (4 * a)

/-- For `a > 0`, `h ≥ 0`, `p ≥ 0` and `x ≥ 0`: `h x / 2 + a x² ≤ p` if and only if
`x ≤ (√(h² + 16 a p) - h) / (4 a)`.

Why it matters: it solves the quadratic count of digits of the thought experiment for the
largest admissible `x`, the "generation `k(p)`". It is algebra, not a statement about the
pulses.
Proof idea: the bound on `x` says `4 a x + h ≤ √(h² + 16 a p)`. For `x ≥ 0` this is the
inequality between the squares, which is `16 a` times the first inequality. -/
theorem digits_le_iff {a h p x : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    h * x / 2 + a * x ^ 2 ≤ p ↔ x ≤ generation a h p := by
  have hD : 0 ≤ h ^ 2 + 16 * a * p := by positivity
  unfold generation
  rw [le_div_iff₀ (by positivity), le_sub_iff_add_le, Real.le_sqrt (by positivity) hD]
  constructor <;> intro hle <;> nlinarith

/-- For `a > 0`, `h ≥ 0` and `p ≥ 0`: `(√(h² + 16 a p) - h) / (4 a) ≤ √(p / a)`.

Why it matters: the root is at most `√(p / a)`, its value without the linear term.
Proof idea: at `x = generation a h p`, `digits_le_iff` gives `h x / 2 + a x² ≤ p`, and the
linear term is not negative, so `a x² ≤ p`. -/
theorem generation_le {a h p : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    generation a h p ≤ Real.sqrt (p / a) := by
  have hg0 : 0 ≤ generation a h p := by
    have hle : h ≤ Real.sqrt (h ^ 2 + 16 * a * p) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg ha.le hp])
    unfold generation
    exact div_nonneg (by linarith) (by positivity)
  have h1 := (digits_le_iff ha hh hp hg0).2 le_rfl
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ ha]
  nlinarith [mul_nonneg hh hg0]

/-- For `a > 0`, `p ≥ 0` and real `h`: `√(p / a) - h / (4 a) ≤ (√(h² + 16 a p) - h) / (4 a)`. With
`generation_le`: for `h ≥ 0` the root differs from `√(p / a)` by at most `h / (4 a)`.

Why it matters: with `generation_le` the root is known up to the error `h / (4 a)`.
Proof idea: `4 a √(p / a) ≤ √(h² + 16 a p)`, because the square of the left side is
`16 a p`. -/
theorem le_generation {a h p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    Real.sqrt (p / a) - h / (4 * a) ≤ generation a h p := by
  have hsq : Real.sqrt (p / a) ^ 2 = p / a := Real.sq_sqrt (by positivity)
  have hpa : a * (p / a) = p := by field_simp
  have hle : 4 * a * Real.sqrt (p / a) ≤ Real.sqrt (h ^ 2 + 16 * a * p) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (4 * a * Real.sqrt (p / a)) ^ 2 = 16 * a * (a * (p / a)) := by
      rw [mul_pow, hsq]
      ring
    rw [this, hpa]
    nlinarith [sq_nonneg h]
  unfold generation
  rw [le_div_iff₀ (by positivity)]
  have h4 : (Real.sqrt (p / a) - h / (4 * a)) * (4 * a) = 4 * a * Real.sqrt (p / a) - h := by
    field_simp
  rw [h4]
  linarith

/-! ## The residual at the origin compared with the time derivative -/

section Origin

open Filter Topology NavierStokesR3 NavierStokesR3.ProblemStatement

/-- **The residual at the origin is eventually below any multiple of the time derivative.** For
every flow with the properties of Theorem 1.1 at viscosity `ν` and `RefinedProperties`, and every
`δ > 0`: for all `t < 1` close to `1` (how close depends on `δ` and on the flow), the residual
`∂ₜu + (u · ∇) u - ν Δu + ∇p` at the origin, which equals the force there, has norm at most `δ`
times the norm of its first term `∂ₜu (t, 0)`. In particular this holds for `δ = β^(-p)`, for
every radix and every precision. It is a comparison of two norms, not a rounding statement.

Why it matters: the thought experiment compares the force at the origin with the time
derivative of the velocity there. Close to the singular time the force is smaller than every
fixed positive multiple of that derivative.
Proof idea: `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative` with the
power one bounds the residual by `1 - t` times the time derivative, and `1 - t < δ` for `t`
close to `1`. -/
theorem residual_origin_le {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : CandidateProperties ν u p f K) (r : RefinedProperties u p f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖navierStokesResidual ν u p t 0‖ ≤
      δ * ‖NavierStokes.ProblemStatement.temporalDerivative u t 0‖ := by
  have hnear : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - δ < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [r.residual_origin_le_temporalDerivative hc 1, hnear] with t ht hδt
  rw [pow_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **The times of the flow round to the singular time.** For every flow with
`RefinedProperties`, every radix `β`, every precision `p ≥ 1` (unbounded exponents) with
`2^(-5 · 10⁶⁹) ≤ β^(-p) / 2` and every round-to-nearest rule: every time `t < 1` at which the
velocity or the pressure does not vanish at some point rounds to `1`. The flow is at rest until
`1 - 2^(-5 · 10⁶⁹)` (field `rest`), and the numbers of the format next to `1` from below are
`β^(-p)` apart.

Why it matters: in such a format every time at which the flow moves is rounded to the singular
time. The whole motion takes place inside one rounding cell of the time variable.
Proof idea: the flow is at rest until `1 - 2^(-5 · 10⁶⁹)`, so such a time lies within less than
`β^(-p) / 2` of one, and a summand of that size is absorbed next to one
(`NavierStokes.Rounding.round_flx_one_add`). -/
theorem time_rounds_to_one (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f)
    (hprec : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ bpow β (-p) / 2) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd t = 1 := by
  have hlate : 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) < t := by
    by_contra hcon
    obtain ⟨hu, hP⟩ := r.rest t (not_lt.1 hcon) x
    rcases hne with h | h
    · exact h hu
    · exact h hP
  have habs : |t - 1| < bpow β (-p) / 2 := by
    rw [abs_of_neg (by linarith)]
    generalize (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) = e at hprec hlate
    linarith
  have h := round_flx_one_add (β := β) p hp rnd (x := t - 1) habs
  rwa [add_sub_cancel] at h

/-- **The times of the flow in radix 2.** For every flow with `RefinedProperties`, every
precision `1 ≤ p ≤ 5 · 10⁶⁹ - 1` (unbounded exponents) and every round-to-nearest rule: every
time `t < 1` at which the velocity or the pressure does not vanish at some point rounds to `1`.

Why it matters: with fewer than `5 · 10⁶⁹` binary digits the time variable does not tell any
time at which the flow moves from the singular time.
Proof idea: `time_rounds_to_one`: for `p ≤ 5 · 10⁶⁹ - 1`, `2^(-5 · 10⁶⁹) ≤ 2^(-p-1)`, which is
half the grid step below one. -/
@[answers precision : family]
theorem time_rounds_to_one_binary (p : ℤ) (hp : 0 < p) (hple : p ≤ 5 * 10 ^ 69 - 1)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {u f : VelocityField} {P : PressureField}
    (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd t = 1 := by
  refine time_rounds_to_one p hp rnd r ?_ ht hne
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hsplit : bpow Numerics.binaryRadix (-p) / 2 = (2 : ℝ) ^ (-p - 1) := by
    rw [bpow_binaryRadix, zpow_sub₀ h2.ne', zpow_one]
  rw [hsplit]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end Origin

end NavierStokes.Experiments.Orders
