/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumPData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumPData

/-!
# The two final inequalities of (4.76) for the odd sector

## Motivation

Are the Gram test and the residual test of the odd sector, computed in integers, below
`(28·10⁻⁸)²` and `(2799·10⁻¹⁰)²`?

## The idea

Two inequalities between natural numbers: the sum over the `25 × 25` entries of the Gram test, and
the sum over the `25` stored column sums of the residual test.

## Main results

All for one example.

* `oddSumQ_check`, `oddSumR_check`.

## Relations

`gramSum`, `residueSum` (`Capture/SumPrograms.lean`); `oddSumGramEntry` (`SumData.lean`),
`oddSumSP` (`SumPData.lean`). `Sums.lean` turns them into the two sums of (4.76).

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- **The Gram test of the odd sector in integers**: the sum of the squares of the entry
bounds over `2 ^ 464`, weighted by integers above `2 ^ 16 / λ̄ᵢ`, is at most
`(28 / 10^8)²`. -/
theorem oddSumQ_check : ∀ _i : Fin 1, (10 ^ 8) ^ 2 *
    gramSum 25 (16 + 54) oddSumGramEntry oddSumLam ≤
      28 ^ 2 * 2 ^ (2 * 464 + 2 * 16) := by
  cega [fast]

/-- **The residual test of the odd sector in integers**: the stored column sums, weighted by
the squares of integers above `2 ^ 16 / λ̄ⱼ`, are at most `(2799 / 10^10)²` on
the common grid. -/
theorem oddSumR_check : ∀ _i : Fin 1, (10 ^ 10) ^ 2 *
    residueSum 25 (16 + 54) oddSumSP oddSumLam ≤
      2799 ^ 2 * (200 * 2 ^ 202 *
        2 ^ (2 * (54 + (40 + 2 * 0) + 98 + 174) + 300 + 2 * 16)) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
