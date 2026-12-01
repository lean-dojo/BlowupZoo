/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnRemainderChecks
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# The remainder of the rule of the ball for the columns is at most `10⁻¹⁴`

## Motivation

The rule over the `2048` nodes of the ball encloses the integral of a pair of fields of the
raw residual columns of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) up to the
errors of the nodes and the remainder `panelRemainder 64 B D` of the rule with `64` panels,
where `B` and `D` bound the derivatives of the orders `64` and `1` of the radial functions of
all pairs. How large is this remainder?

## The idea

One bound `columnRadialBound n` serves all pairs, and it is at most a rational number once
five tests of the band lists of the tables pass (`columnRadialBound_one_le`,
`columnRadialBound_64_le`). The kernel has run the tests: the two on the weights of the modes
in `RemainderWeights.lean`, the three on the band lists in
`ExactCert/OddPrograms/ColumnRemainderChecks.lean`, which reads the lists as stored rows of
natural numbers. The
derivative of order `1` is then at most `4.62 · 10¹³` and the one of order `64` at most
`3.33 · 10¹³⁰`. The remainder divides the second by `64!` and by `4⁶⁵`, and is a rational
number below `4 · 10⁻¹⁵`.

## Main results

* `ruleRemainder` (definition): `10⁻¹⁴`.
* `panelRemainder_columnRadialBound_le_ruleRemainder` (one example, the November data and the
  rule with `64` panels; no hypothesis): the remainder of the rule at the bounds of the
  derivatives of the columns is at most `ruleRemainder`.

## Relations

Uses `columnRadialBound_one_le`, `columnRadialBound_64_le`,
`panelRemainder_le_panelRemainder` (`RemainderNumbers.lean`), `weightsOk_one`,
`weightsOk_high`, `length_columnBandSum_le` (`RemainderWeights.lean`),
`OddPrograms.columnBandSum_nonneg`, `tableTableOk_one`, `tableTableOk_high`, `mixedSumOk_one`,
`mixedSumOk_high` (`ExactCert/OddPrograms/ColumnRemainderChecks.lean`) and
`BallRule.panelRemainder` (`Exact/BallRule/PanelRule.lean`). The result is the hypothesis `hη`
of `abs_integral_ball_inner_blockField_columnTableField_sub_ballGramValue_le`
(`RuleNumbers.lean`). `November.cross_remainder_le`
(`Exact/Forcing/CrossRadialConstants.lean`) is the statement of this kind for the rule with
`40` panels and the pairs of a stored odd field with the functions `ψ̄_a`.

## What stays open

Nothing here. The number is not sharp, and it need not be: the errors of the nodes are about
`10⁻⁷`.
-/

@[expose] public noncomputable section

open NavierStokes.Nonuniqueness.Exact.BallRule (panelRemainder)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **The bound of the remainder of the rule with `64` panels for the columns**: `10⁻¹⁴`. -/
def ruleRemainder : ℝ := 1 / 10 ^ 14

/-- **The remainder of the rule with `64` panels for the columns is at most `10⁻¹⁴`.** The
tests of the band lists give the bound
`2 · 22² · 144251 · 10⁵ + 2 · 32 · 22 · 1.415 · 1030 · 11868865 + 3 · 32² · 1030² · 2400`, at
most `4.62 · 10¹³`, of the derivatives of order `1` of the radial functions of all pairs, and
the bound
`2 · 22² · 328749 · 10¹²² + 2 · 32 · 22 · 1.415 · 1030 · 7 · 10¹²² + 3 · 32² · 1030² · 45 · 10¹⁰⁸`,
at most `3.33 · 10¹³⁰`, of their derivatives of order `64`. The remainder
`64 ((1/4)² D · 10⁻²⁹ + (1/4)⁶⁵ (B / 64!) · 17 · 10⁻²⁰)` at these two numbers is a rational
number below `4 · 10⁻¹⁵`. -/
theorem panelRemainder_columnRadialBound_le_ruleRemainder :
    panelRemainder 64 (columnRadialBound 64) (columnRadialBound 1) ≤ ruleRemainder := by
  have hB := columnRadialBound_64_le OddPrograms.tableTableOk_high weightsOk_high
    OddPrograms.columnBandSum_nonneg (fun i ↦ (length_columnBandSum_le i).trans (by decide))
    OddPrograms.mixedSumOk_high (by norm_num)
  have hD := columnRadialBound_one_le OddPrograms.tableTableOk_one weightsOk_one
    OddPrograms.columnBandSum_nonneg (fun i ↦ (length_columnBandSum_le i).trans (by decide))
    OddPrograms.mixedSumOk_one (by norm_num)
  refine (panelRemainder_le_panelRemainder hB hD).trans ?_
  unfold panelRemainder ruleRemainder oddAmplitude
  norm_num

end NavierStokes.Nonuniqueness.Exact.OddBall
