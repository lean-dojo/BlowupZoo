/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialBudget
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.CrossBudget

/-!
# The remainder of the radial rule for the Gram matrix of the fields `Q ψ̄_a + P_a`

## Motivation

The Gram entries on the ball of the fields `P_a + Q ψ̄_a` of the certificate of (4.77) of Hou,
Wang and Yang (arXiv:2509.25116v3, p. 43) are read from the node family up to the error of the
nodes and the remainder `2π c` of the radial rule
(`abs_integral_ball_inversePairing_sub_le_of_radialBound`). Which number is `c`?

## The idea

The remainder constant of the rule with `40` panels of `32` nodes is
`40 ((2/5)² D · 10⁻²⁹ + (2/5)⁶⁵ B / 64! · 17 · 10⁻²⁰)` for bounds `D`, `B` of the derivatives of
orders `1` and `64` of the radial function. These are the finite sums `inverseRadialBound a b 1`
and `inverseRadialBound a b 64`, which `inverseRadialBound_le_of_budgets` bounds by three kinds
of numbers: the double sums `2400` and `45 · 10^108` of the Gram integrand of the November `Q`,
the single sums `520` and `12 · 10^112` of the mixed pairs, and a bound `33 / 100` of the sums
of the absolute values of the coefficients of the stored table. With them `D ≤ 1.5 · 10^14`,
`B ≤ 4 · 10^120` and the constant is at most `2⁻³⁸`.

## Main results

All for one example, the November data and the stored table.

* `inverseCrossWeight_one_le`, `inverseCrossWeight_64_le`: the budgets of the mixed pairs.
* `inverseRadialBound_le_of_budgets_rat` (all `n`, all bounds of the budgets): the bound of
  `inverseRadialBound_le_of_budgets` with `1415 / 1000` in place of `√2`.
* `inverse_remainder_constant_le`: the remainder constant for the three kinds of numbers is at
  most `2⁻³⁸`.
* `abs_integral_ball_inversePairing_sub_le_of_coefSums` (conditional on the flags and the table
  tests of the node family and on the bound `33 / 100` of the coefficient sums): for `a ≤ b`
  the integral over the ball of `inversePairing a b` is within
  `tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
  G_bb + 2π / 2 ^ 38` of `G_ab = tabGramValue 18 inverseBallOut a b`.

## Relations

`inverseRadialBound_le_of_budgets`, `inverseGramWeight_one_le`, `inverseGramWeight_64_le`
(`BallRadialBudget.lean`); `sum_tableBudget_cross_one_le`, `sum_tableBudget_cross_64_le`
(`ExactCert/Forcing/CrossBudget.lean`);
`abs_integral_ball_inversePairing_sub_le_of_radialBound` (`BallRadialTerms.lean`). The twin for
the fields `Q ψ̄_a` alone is `gram_remainder_constant_le` with the constant `2⁻⁶³` times the
two amplitudes (`ExactCert/Forcing/GramBudget.lean`); level 8's twin for its own table is
`evenTable_remainder_le` (`Profile/FiniteRank/IntermediateBallRule.lean`).

## What stays open

The bound `33 / 100` of the sums of the absolute values of the coefficients of the stored
table is a hypothesis: it needs a kernel check of the table (float values from the file of the
table, not proved: the largest sum is `0.3275`, for the radial component of the field `0`).
The flags and the table tests of the node family are hypotheses too.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (sqrt_two_le_1415)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The budget of the mixed pairs of order `1` is at most `520`. -/
theorem inverseCrossWeight_one_le : inverseCrossWeight 1 ≤ 520 := by
  unfold inverseCrossWeight inverseCrossRate
  exact sum_tableBudget_cross_one_le

/-- The budget of the mixed pairs of order `64` is at most `12 · 10^112`. -/
theorem inverseCrossWeight_64_le : inverseCrossWeight 64 ≤ 12 * 10 ^ 112 := by
  unfold inverseCrossWeight inverseCrossRate
  exact sum_tableBudget_cross_64_le

/-- **The finite sum from bounds of the three kinds of budgets, without `√2`.** The bound of
`inverseRadialBound_le_of_budgets` with `√2 ≤ 1415 / 1000`:

`inverseRadialBound a b n ≤
  3 (968 (1454 / 22) ^ n S² + 2 · 704 · 1.415 S · 4500 W) + 32² · 3 · 4500² K`. -/
theorem inverseRadialBound_le_of_budgets_rat (a b : Fin 18) {n : ℕ} {S W K : ℝ}
    (hSa : ∀ k, inverseCoefSum a k ≤ S) (hSb : ∀ k, inverseCoefSum b k ≤ S)
    (hW : inverseCrossWeight n ≤ W) (hK : inverseGramWeight n ≤ K) :
    inverseRadialBound a b n ≤
      3 * (968 * (1454 / 22) ^ n * (S * S) + 2 * (704 * (1415 / 1000) * S * (4500 * W))) +
        32 ^ 2 * (3 * (4500 * 4500) * K) := by
  have h := inverseRadialBound_le_of_budgets a b hSa hSb hW hK
  have hS0 : 0 ≤ S := (inverseCoefSum_nonneg a 0).trans (hSa 0)
  have hW0 : 0 ≤ W := (inverseCrossWeight_nonneg n).trans hW
  have hs : 704 * √2 * S * (4500 * W) ≤ 704 * (1415 / 1000) * S * (4500 * W) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sqrt_two_le_1415 (by norm_num)) hS0)
      (mul_nonneg (by norm_num) hW0)
  have hstep : 3 * (968 * (1454 / 22 : ℝ) ^ n * (S * S) + 2 * (704 * √2 * S * (4500 * W))) +
      32 ^ 2 * (3 * (4500 * 4500) * K) ≤
      3 * (968 * (1454 / 22) ^ n * (S * S) + 2 * (704 * (1415 / 1000) * S * (4500 * W))) +
        32 ^ 2 * (3 * (4500 * 4500) * K) :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hs (by norm_num))) (by norm_num)) le_rfl
  exact h.trans hstep

/-- **The remainder constant of the rule with `40` panels** for the bounds of the derivatives
of orders `1` and `64` of the radial function that follow from the coefficient sums `33 / 100`,
the single sums `520` and `12 · 10^112` and the double sums `2400` and `45 · 10^108`: at most
`2 ^ (-38)`. -/
theorem inverse_remainder_constant_le :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 *
          (3 * (968 * (1454 / 22) ^ 1 * (33 / 100 * (33 / 100)) +
              2 * (704 * (1415 / 1000) * (33 / 100) * (4500 * 520))) +
            32 ^ 2 * (3 * (4500 * 4500) * 2400)) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) *
          ((3 * (968 * (1454 / 22) ^ 64 * (33 / 100 * (33 / 100)) +
              2 * (704 * (1415 / 1000) * (33 / 100) * (4500 * (12 * 10 ^ 112)))) +
            32 ^ 2 * (3 * (4500 * 4500) * (45 * 10 ^ 108))) /
              ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 38 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the node family
(conditional).** Let the flag of the kernel be `1` and the test of the table sums pass at all
`1280` nodes, and let the sums of the absolute values of the coefficients of the stored table
be at most `33 / 100` for every field and every component. Then for `a ≤ b` the integral over
the ball of `inversePairing a b` is within
`tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
G_bb + 2π / 2 ^ 38` of `G_ab = tabGramValue 18 inverseBallOut a b`. The second term is the
remainder of the radial rule. -/
theorem abs_integral_ball_inversePairing_sub_le_of_coefSums
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true)
    (hS : ∀ c : Fin 18, ∀ k : Fin 3, inverseCoefSum c k ≤ 33 / 100) {a b : Fin 18}
    (hab : a ≤ b) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * (1 / 2 ^ 38) := by
  have h1 := inverseRadialBound_le_of_budgets_rat a b (hS a) (hS b) inverseCrossWeight_one_le
    inverseGramWeight_one_le
  have h64 := inverseRadialBound_le_of_budgets_rat a b (hS a) (hS b) inverseCrossWeight_64_le
    inverseGramWeight_64_le
  have hF : (0 : ℝ) < ((2 * 32).factorial : ℝ) := by positivity
  have e1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (32 / 40 / 2) ^ 2))
    (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 29)
  have e2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h64 hF.le)
      (by positivity : (0 : ℝ) ≤ 17 / 10 ^ 20))
    (by positivity : (0 : ℝ) ≤ (32 / 40 / 2) ^ (2 * 32 + 1))
  have hmono := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by norm_num : (0 : ℝ) ≤ 40)
  exact abs_integral_ball_inversePairing_sub_le_of_radialBound hflags habs hab
    (hmono.trans inverse_remainder_constant_le)

end NavierStokes.Nonuniqueness.Exact.November
