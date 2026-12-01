/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Totals
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.TotalEnclosure
import CAS.Numerics.Tactic
import Mathlib.Tactic.IntervalCases

/-!
# The ball integrals of the raw residual columns, enclosed under one hypothesis

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) follows from
three statements whose numbers fit two inequalities
(`OddMatrix.residual_le_of_ballEnclosures`). One of them is
`OddMatrix.BallEnclosures r₁₂ r_Ω`: the integrals over the ball `Ω` of radius `32` of the
pairings of the 25 raw residual columns `E_j` at the stored eigenvalue with the fields `q_i`
and with each other are within `r₁₂` and `r_Ω` of the stored centres of `G_BR` and `GR`. Does
the node family of the ball give that, with `r₁₂ = 2·10⁻⁶` and `r_Ω = 1.4·10⁻⁶`?

## The idea

The family has `2048` nodes in `64` panels and five blocks of `30` fields: the 25 columns
`X_j`, which are the columns `E_j` with the stored eigenfunction `v_raw` in the place of the
normalized one, and five of the fields `Q ψ̄_i` (`q_i = ν_i⁻¹ Q ψ̄_i`, with `ν_i` the retained
odd eigenvalue). Every node passed its six checks (`oballNodeChecks`), and the total of a
block is one natural number whose slots are the weighted sums of the pair slots over the
nodes; two slots hold the value of a pair of fields. The kernel reads five facts from the
five totals:

* the parts of the values that multiply `π / 2` vanish;
* the diagonal values of the columns are at most `4.2·10⁻⁴`;
* the diagonal values of all fields are at most `96`;
* the `625` values of the pairs of a column and a field `Q ψ̄_i`, divided by `ν_i`, are within
  `10⁻⁷` of the centres of `G_BR`;
* the `325` values of the pairs of two columns, read from the block `0`, are within `10⁻⁶` of
  the centres of `GR`.

`ballEnclosures_of_nodeChecks_of_total_tests` takes the checks and the five facts to the two
enclosures, if `‖v_raw‖⁻¹` is within `10⁻⁹` of `1`: the columns differ by
`E_j = X_j - μ_j (‖v_raw‖⁻¹ - 1) v_raw`, with `μ_j` the stored multiplier of the column
(`November.multiplier`; `Exact/OddBall/Columns.lean`).

## Main results

All for one example, the November data and the rule with `64` panels.

* `oballTotals` (definition), `signedSlot_oballTotals`: the five totals as one function, and
  their slots.
* `piSlotsVanish_oballTotals`, `diagSlotsLe_columns_oballTotals`, `diagSlotsLe_oballTotals`,
  `crossSlotsNear_oballTotals`, `gramSlotsNear_oballTotals`: the five facts, kernel checks.
* `ballEnclosures_of_abs_inv_rawNorm_sub_one_le` (conditional on
  `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹` only): `BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)`.

## Relations

`oballNodeChecks`, `oballTotalG<g>`, `oballTotalSlotG<g>` (`Totals.lean`, generated);
`piSlotsVanish`, `diagSlotsLe`, `crossSlotsNear`, `gramSlotsNear` (`TotalTests.lean`);
`ballEnclosures_of_nodeChecks_of_total_tests` (`TotalEnclosure.lean`).
`OddMatrix.residual_le_of_ballEnclosures` (`ExactCert/OddMatrix/BallEnclosures.lean`) takes the
conclusion to (4.78), with the bound of the raw residual of the eigenpair and a bound of the 25
integrals `∫_{ℝ³ ∖ Ω} |T_j|²` of the table parts `T_j` of the columns `E_j` off the ball.
`November.gramQOdd_enclosure` (`ExactCert/OddQGram/Bound.lean`) is the statement of this kind
for the matrix `GQ`.

The centres are floating-point values of a quadrature in Python, rounded to the grid `2⁻³⁰`
(`ExactCert/OddMatrix/BlockData.lean`). They are not trusted: the tests compare them with the
totals that the kernel computes. The centres of `GR` are those of the integral over the whole
space, so the values read from the block `0` differ from them mainly by the parts off the
ball, `∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩`. The largest difference is `4.64·10⁻⁷`, at the diagonal entry
`(1, 1)` (evaluated outside Lean from the totals; the test proves `10⁻⁶`).

## What stays open

The bound `10⁻⁹` of `‖v_raw‖⁻¹ - 1` is a hypothesis of the last theorem, and nothing that this
module imports proves it: `OddFields.abs_inv_rawNorm_sub_one_le`
(`ExactCert/OddFields/CrossFinal.lean`) gives `2.001·10⁻⁶`. (4.78) is not proved here: it
needs that bound and the bound of the 25 integrals of the table parts off the ball.
-/

@[expose] public noncomputable section

-- The kernel checks of this module are elaborated one after the other, so that the module
-- holds the memory of one check at a time.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelSlotSum)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (BallEnclosures)
open NavierStokes.Nonuniqueness.Exact.November (rawNorm)

/-- The totals of the five blocks of the ball family, and `0` for `g ≥ 5`. -/
def oballTotals (g : ℕ) : ℕ :=
  List.getD [oballTotalG0, oballTotalG1, oballTotalG2, oballTotalG3, oballTotalG4] g 0

/-- **The slots of the five totals**: for `g < 5` and `k < 930` the signed slot `k` of the
total of the block `g` is the sum over the `2048` nodes of the slot `k` of the outputs of the
block with the scaled integer weights. -/
theorem signedSlot_oballTotals : ∀ g < 5, ∀ k < 930,
    signedSlot 256 k (oballTotals g) = panelSlotSum panelScale 64 (ballBlockOut g) k := by
  intro g hg
  interval_cases g
  exacts [oballTotalSlotG0, oballTotalSlotG1, oballTotalSlotG2, oballTotalSlotG3,
    oballTotalSlotG4]

/-- The parts that multiply `π / 2` vanish in all `465` pairs of each of the five totals: a
kernel check. -/
theorem piSlotsVanish_oballTotals : piSlotsVanish oballTotals = true := by
  cega

/-- The diagonal values of the 25 columns are at most `4.2·10⁻⁴` in the five totals: a kernel
check. -/
theorem diagSlotsLe_columns_oballTotals : diagSlotsLe 25 42 (10 ^ 5) oballTotals = true := by
  cega

/-- The diagonal values of all `30` fields of a block are at most `96` in the five totals: a
kernel check. -/
theorem diagSlotsLe_oballTotals : diagSlotsLe 30 96 1 oballTotals = true := by
  cega

/-- The `625` numbers `ν_i⁻¹ G`, `i`, `j < 25`, are within `10⁻⁷` of the stored centres of
`G_BR`: `G` is the value of the pair of the column `j` and the field `Q ψ̄_i`, read from the
total of the block `⌊i / 5⌋`, and `ν_i` is the retained odd eigenvalue
(`q_i = ν_i⁻¹ Q ψ̄_i`). A kernel check. -/
theorem crossSlotsNear_oballTotals : crossSlotsNear 1 (10 ^ 7) oballTotals = true := by
  cega

/-- The `325` values of the pairs of two columns `i ≤ j`, read from the total of the block
`0`, are within `10⁻⁶` of the stored centres of `GR`: a kernel check. -/
theorem gramSlotsNear_oballTotals : gramSlotsNear 1 (10 ^ 6) (oballTotals 0) = true := by
  cega

/-- **The ball integrals of the raw residual columns are within `2·10⁻⁶` and `1.4·10⁻⁶` of
the stored centres of `G_BR` and `GR`**, for the November data, if `‖v_raw‖⁻¹` is within
`10⁻⁹` of `1`: for all `i`, `j < 25`, with the columns `E_j` at the stored eigenvalue and `Ω`
the ball of radius `32`,

`|∫_Ω ⟨q_i, E_j⟩ - centerBR i j / 2^30| ≤ 2·10⁻⁶` and
`|∫_Ω ⟨E_i, E_j⟩ - centerR i j / 2^30| ≤ 1.4·10⁻⁶`.

Every one of the `2048` nodes of the rule with `64` panels passed its checks, and the five
totals pass the five tests of `ballEnclosures_of_nodeChecks_of_total_tests`. -/
theorem ballEnclosures_of_abs_inv_rawNorm_sub_one_le (hρ : |rawNorm⁻¹ - 1| ≤ 1 / 10 ^ 9) :
    BallEnclosures (2 / 10 ^ 6) (14 / 10 ^ 7) :=
  ballEnclosures_of_nodeChecks_of_total_tests oballNodeChecks signedSlot_oballTotals
    piSlotsVanish_oballTotals diagSlotsLe_columns_oballTotals diagSlotsLe_oballTotals
    crossSlotsNear_oballTotals gramSlotsNear_oballTotals hρ

end NavierStokes.Nonuniqueness.Exact.OddBall
