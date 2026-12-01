/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BallAssemblyChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.RuleNumbers
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.RemainderBound
import FloatLib.Tactic.Interval

/-!
# `BallEnclosures` from the checks of the nodes and five tests of the totals

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to
`OddMatrix.BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)`: the integrals over the ball of radius `32` of
the pairings of the raw residual columns with the fields `q_i` and with each other are within
these radii of the stored centres of `G_BR` and `GR`. The rule over the nodes, the bound of its
remainder and the tests of the totals are proved with parameters. Which statement is left for
the kernel when every number is chosen?

## The idea

`ballEnclosures_of_total_tests` takes the totals, the tests on them, the pair enclosures of
the rule and inequalities between numbers. The pair enclosures hold with the errors
`ruleSlotError`, `ruleRounding`, `ruleFieldError` of the nodes and the remainder
`ruleRemainder` as soon as every node has its checks. The numbers of the tests are chosen from
the float values of the stored centres: the diagonal values of the columns are at most
`4.2·10⁻⁴` (the largest centre is `4.18·10⁻⁴`), those of the fields `Q ψ̄_i` at most `96`
(`95.4`), the entries `ν_i⁻¹ G` are within `10⁻⁷` of the centres of `G_BR`, and the entries of
the block `0` within `10⁻⁶` of the centres of `GR`, which are those of the integral over the
whole space: the part off the ball is up to `4.64·10⁻⁷`. With these numbers the error of a
pair of two columns is at most `5.2·10⁻⁸`, of a column and a field `Q ψ̄_i` at most `2·10⁻⁷`,
and the two conditions on the radii read `1.38·10⁻⁶ ≤ 2·10⁻⁶` and `1.054·10⁻⁶ ≤ 1.4·10⁻⁶`.

## Main results

* `ballEnclosures_of_nodeChecks_of_total_tests` (one example, the November data and the rule
  with `64` panels; all totals whose slots are the sums of the rule; conditional on the checks
  of the `2048` nodes, on five tests of the totals and on `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹`):
  `BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)`.

## Relations

Uses `ballEnclosures_of_total_tests` (`BallAssemblyChecks.lean`),
`abs_integral_ball_inner_blockField_columnTableField_sub_ballGramValue_le`, `ruleSlotError`,
`ruleRounding`, `ruleFieldError` (`RuleNumbers.lean`),
`panelRemainder_columnRadialBound_le_ruleRemainder` (`RemainderBound.lean`), the tests of
`TotalTests.lean` and FloatLib's `interval`. `OddMatrix.residual_le_of_ballEnclosures`
(`ExactCert/OddMatrix/BallEnclosures.lean`) takes the conclusion.

## What stays open

The checks of the nodes and the five tests are hypotheses here. For the family,
`oballNodeChecks` (`Totals.lean`) has the first, from the node modules, and `Bound.lean` has
the five tests, kernel evaluations on the totals. The bound `10⁻⁹` of `‖v_raw‖⁻¹ - 1` is a
hypothesis, and nothing that this module imports proves it:
`OddFields.abs_inv_rawNorm_sub_one_le` (`ExactCert/OddFields/CrossFinal.lean`) gives
`2.001·10⁻⁶`, and the condition on `r₁₂` needs `1.7·10⁻⁹` or less.
-/

@[expose] public noncomputable section

open MeasureTheory CAS.Numerics Real
open NavierStokes.Nonuniqueness.Exact.BallRule (panelSlotSum panelGramError)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (BallEnclosures)
open NavierStokes.Nonuniqueness.Exact.November (rawNorm)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **`BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)` from the checks of the nodes and five tests of the
totals.** Let every node of the rule with `64` panels have its checks, let `Tot g`, `g < 5`,
be natural numbers whose signed slots `k < 930` are the weighted sums of the pair slots of the
block `g` over the nodes, and let them pass the tests

* `piSlotsVanish`: the parts of the values that multiply `π / 2` vanish;
* `diagSlotsLe 25 42 (10^5)`: the diagonal values of the columns are at most `4.2·10⁻⁴`;
* `diagSlotsLe 30 96 1`: all diagonal values are at most `96`;
* `crossSlotsNear 1 (10^7)`: the entries `ν_i⁻¹ G` are within `10⁻⁷` of the centres of `G_BR`;
* `gramSlotsNear 1 (10^6)` for `Tot 0`: the entries are within `10⁻⁶` of the centres of `GR`.

If `‖v_raw‖⁻¹` is within `10⁻⁹` of `1`, then `BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)` holds. The
rule over the nodes encloses every pair with the errors of `RuleNumbers.lean` and the
remainder `ruleRemainder`; the errors of a pair at the bounds of the diagonal values are at
most `5.2·10⁻⁸`, `2·10⁻⁷` and `4·10⁻⁷`, the norms on the ball of the columns and of the fields
`Q ψ̄_i` are at most `0.021` and `9.8`, and the two conditions of
`ballEnclosures_of_total_tests` are inequalities between these numbers. -/
theorem ballEnclosures_of_nodeChecks_of_total_tests {Tot : ℕ → ℕ}
    (hchecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out)
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) (hdiagc : diagSlotsLe 25 42 (10 ^ 5) Tot = true)
    (hdiagq : diagSlotsLe 30 96 1 Tot = true) (hcross : crossSlotsNear 1 (10 ^ 7) Tot = true)
    (hgram : gramSlotsNear 1 (10 ^ 6) (Tot 0) = true)
    (hρ : |rawNorm⁻¹ - 1| ≤ 1 / 10 ^ 9) : BallEnclosures (2 / 10 ^ 6) (14 / 10 ^ 7) := by
  refine ballEnclosures_of_total_tests (εc := 52 / 10 ^ 9) (εq := 2 / 10 ^ 7)
    (εqq := 4 / 10 ^ 7) (sc := 21 / 1000) (sq := 98 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hslot hpi hdiagc hdiagq hcross hgram ruleFieldError_nonneg
    (abs_integral_ball_inner_blockField_columnTableField_sub_ballGramValue_le hchecks
      panelRemainder_columnRadialBound_le_ruleRemainder)
    ?_ ?_ ?_ hρ (by norm_num) (by norm_num) ?_ (by norm_num) ?_ ?_ ?_
  -- the errors of a pair at the bounds of the diagonal values
  iterate 3
    push_cast
    unfold panelGramError ruleSlotError ruleRounding ruleFieldError ruleRemainder
    interval
  -- the squares of the bounds of the two norms, and the two conditions on the radii
  all_goals
    push_cast
    interval

end NavierStokes.Nonuniqueness.Exact.OddBall
