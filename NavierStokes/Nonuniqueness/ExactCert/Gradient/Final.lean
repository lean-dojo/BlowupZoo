/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Rows
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Sound

/-!
# (4.86) for the November data

## Motivation

Is (4.86) of arXiv:2509.25116v3 (p. 43) true for the 18 even inverse fields of the authors'
data of November 2026?

## The idea

The display follows from the node tests by `aggregate_le_of_rowChecks` of `Sound.lean`, which is
proved and built. The gradients are bounded at the nodes. The form of (7.2) for the Euclidean
norm of several trigonometric polynomials
(`PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_quadrant_grid`, staged; not in the paper) carries
the bounds to all points. The squares of the 18 bounds add up to at most `0.37²`. This module
applies that theorem to `rows_all` of `Rows.lean`, which says that the node tests pass on
every tested row of every field.

The 260 modules of node tests pass in the kernel, so the display is a theorem with no
hypothesis.

## Main results

* `aggregate_le` (one example, the November data): `(∑_j ‖∇φ_j^U‖²_{L^∞})^{1/2} ≤ 0.37`, with the
  Frobenius norm of the matrix `∇φ_j^U`, away from the origin.

## Relations

`November.GradAggregateLe` is stated in `Candidates/InverseEven.lean`, next to (4.85), which
`Interaction.aggregate_le` proves. Both enter the constant `M₃` of (4.33) and Proposition 1 for the
November profile (`November.exists_profilePerturbation_of_inputs`). The certificate bounds the
Frobenius norm itself; the authors bound the nine entries one by one, see `Sound.lean`.

## What stays open

Nothing for (4.86) at the November data. The kernel build of the node tests took 19,526 s of
module time for 258 of the 260 modules (28 to 159 s each, eight at a time, 3,377 s of wall
time, at most 4.2 GB a process; measured) and 60 s and 68 s for the first two. The bound that
the tests give is `0.364261`; the authors print `0.369356` for their sum of nine suprema.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Gradient

/-- **(4.86), p. 43, for the November data**: `(∑_j ‖∇φ_j^U‖²_{L^∞})^{1/2} ≤ 0.37` for the 18 even
inverse fields, with the Frobenius norm of the matrix. There are bounds `ρ_j` of the norms of
the `∇φ_j^U` away from the origin, with `(∑_j ρ_j²)^{1/2} ≤ 0.37`. The proof applies
`aggregate_le_of_rowChecks` to `rows_all`, the node tests of 12,238 rows of 613 nodes. The form of
(7.2) for the Euclidean norm of several trigonometric polynomials
(`sum_sq_eval_le_of_quadrant_grid`, staged; not in the paper) gives the bounds at all points. -/
theorem aggregate_le : November.GradAggregateLe := aggregate_le_of_rowChecks rows_all

end NavierStokes.Nonuniqueness.Exact.Gradient
