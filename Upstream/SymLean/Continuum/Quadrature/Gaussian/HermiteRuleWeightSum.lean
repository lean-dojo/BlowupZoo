/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.Gaussian.HermiteRule

/-!
# The value weights of a Hermite rule add up to `2`

## Motivation

A `HermiteRule n` on `[-1, 1]` has value weights `wᵢ` and slope weights `vᵢ`. A bound of a sum
over the nodes of a composite rule, of errors or of squares of errors, needs the total of the
value weights. What is it?

## The idea

The defect of the moment of the degree `0` is `∑ wᵢ - 2`: at the degree `0` the nodes enter
with the power `0` and the slope weights with the factor `0`, and `∫₋₁¹ 1 = 2`. So a rule
whose moment of the degree `0` is exact has `∑ wᵢ = 2`, an identity between rational numbers.
A rule with `n > 0` nodes and exact moments below the degree `2 n` is such a rule.

## Main results

* `HermiteRule.momentDefect_zero` (scope: all rules, any number of nodes; no hypothesis):
  `q.momentDefect 0 = ∑ i, q.weight i - 2` in `ℚ`.
* `HermiteRule.sum_weight_of_momentDefect_zero` (scope: all rules, any number of nodes, whose
  moment of the degree `0` is exact): `∑ i, q.weight i = 2` in `ℚ`.
* `HermiteRule.sum_weight` (scope: all rules with `n > 0` nodes and exact moments below the
  degree `2 n`): `∑ i, (q.weight i : ℝ) = 2`, the cast of the second statement.

## Relations

`HermiteRule.momentDefect` (`CAS/Continuum/Quadrature/Gaussian/HermiteRule.lean`),
`Polynomial.unitMoment` (`CAS/Polynomial/CoefficientList.lean`). The hypothesis of the third
statement is the first part of `HermiteRule.Valid`. The statements of this kind for the two other
structures of rules are `GaussianRule.sum_weights`
(`CAS/Continuum/Quadrature/Gaussian/Weighted.lean`) and `ExactToDegree.sum_weight`
(`CAS/Continuum/Quadrature/NodalRule.lean`). In BlowupZoo, `BallRule.sum_radialRule_weight`
(`NavierStokes/Nonuniqueness/Exact/BallRule/TableWeightSum.lean`) is the case of the rule with
`32` nodes of the ball pairings.

## What stays open

Nothing of the sum of the value weights. A rule with `n = 0` has no weight and its sum is `0`,
so its moment of the degree `0` is not exact.
-/

@[expose] public section

namespace CAS.Continuum.HermiteRule

variable {n : ℕ}

/-- **The defect of the moment of the degree `0` of a Hermite rule is the sum of its value
weights less `2`**, for every rule and every number of nodes: at the degree `0` every node
enters with the power `0`, every slope weight with the factor `0`, and the moment of the
interval `[-1, 1]` is `2`. -/
theorem momentDefect_zero (q : HermiteRule n) : q.momentDefect 0 = ∑ i, q.weight i - 2 := by
  simp [momentDefect, Polynomial.unitMoment]

/-- **The value weights of a rule whose moment of the degree `0` is exact add up to `2`**, in
the rational numbers, for every number of nodes: the defect of that moment is the sum of the
value weights less `2` (`momentDefect_zero`). -/
theorem sum_weight_of_momentDefect_zero (q : HermiteRule n) (h : q.momentDefect 0 = 0) :
    ∑ i, q.weight i = 2 :=
  sub_eq_zero.mp (q.momentDefect_zero.symm.trans h)

/-- **The value weights of a rule with exact moments add up to `2`.** For every rule `q` with
`n > 0` nodes whose moments below the degree `2 n` are exact, `∑ i, (q.weight i : ℝ) = 2`: the
cast of `sum_weight_of_momentDefect_zero` at the moment of the degree `0`, which is below
`2 n`. -/
theorem sum_weight (q : HermiteRule n) (hn : 0 < n)
    (hq : ∀ k < 2 * n, q.momentDefect k = 0) : ∑ i, (q.weight i : ℝ) = 2 := by
  exact_mod_cast q.sum_weight_of_momentDefect_zero (hq 0 (by omega))

end CAS.Continuum.HermiteRule
