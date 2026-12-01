/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Reduction
public import Upstream.SymLean.Numerics.FinListSum

/-!
# The known sums of the final inequality of (4.77), as rational programs

## Motivation

The final inequality of the reduction of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) has two double sums over the `18` fields. The second has no unknown: it is made of the
two rational Gram matrices read from kernel-checked totals and of the certified bounds of the
stored table outside the ball. How can the kernel evaluate it?

## The idea

A double sum over `Fin m × Fin n` is written with sums of lists (`CAS.Numerics.finListSum2`).
The term of the second sum is written as a rational number; so is the term
`|C_ij| + 1.3 · 10⁻⁷` of the first sum, for a uniform bound of the operator part.

## Main results

Definitions only, for one example, the November data and the stored table.

* `inverseSecondTerm`, `inverseSecondSumProg`: the term and the program of the second sum.
* `evenQAbsSumProg`: the program of the sum of `|C_ij| + 1.3 · 10⁻⁷`.

## Relations

`evenQGramQ`, `evenQTotalLit`, `inverseBallGramQ`, `inverseBallTotalLit`, `inverseOutsideNum`;
`CAS.Numerics.finListSum2` (staged for SymLean in `Upstream/SymLean/Numerics/FinListSum.lean`).
`FinalSum.lean` and `FinalUniform.lean` hold the values and the theorems.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics (finListSum2)

/-- The term `(i, j)` of the second double sum of the final inequality of (4.77), a rational
number: `C_ij G_ij + |C_ij| η + ε (|G_ij| + η) + (|C_ij| + ε) p_i p_j` with
`C = evenQGramQ evenQTotalLit`, `G = inverseBallGramQ inverseBallTotalLit`, `ε = 13 / 10 ^ 8`,
`η = 31 / 10 ^ 11` and `p_j = inverseOutsideNum j / 10 ^ 7`. -/
def inverseSecondTerm (i j : Fin 18) : ℚ :=
  evenQGramQ evenQTotalLit i j * inverseBallGramQ inverseBallTotalLit i j +
    |evenQGramQ evenQTotalLit i j| * (31 / 10 ^ 11) +
    13 / 10 ^ 8 * (|inverseBallGramQ inverseBallTotalLit i j| + 31 / 10 ^ 11) +
    (|evenQGramQ evenQTotalLit i j| + 13 / 10 ^ 8) *
      ((inverseOutsideNum i : ℚ) / 10 ^ 7 * ((inverseOutsideNum j : ℚ) / 10 ^ 7))

/-- The second double sum of the final inequality of (4.77), by list sums. -/
def inverseSecondSumProg : ℚ := finListSum2 inverseSecondTerm

/-- The sum of `|C_ij| + 13 / 10 ^ 8` over the `18 × 18` pairs, by list sums: the factor of
`X²` in the first double sum of the final inequality when every `x j` is at most `X`. -/
def evenQAbsSumProg : ℚ :=
  finListSum2 fun i j : Fin 18 ↦ |evenQGramQ evenQTotalLit i j| + 13 / 10 ^ 8

end NavierStokes.Nonuniqueness.Exact.November
