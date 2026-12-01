/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowsNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms

/-!
# The leaves of the row expressions past the 27th are zero

## Motivation

The statements about the row expressions of the operator part of (4.77) of arXiv:2509.25116v3
(p. 43) speak of leaves `l` for every natural number `l`, because a row expression is indexed
by the natural numbers. The program and the exact side have 27 leaves. What are the leaves
with an index from `27` on?

## The idea

Both are zero by definition: the list of the leaves of the program has 27 entries and is read
with the default `0`, and the exact leaves are defined by cases with the last case `0`. An
index `l ≥ 27` is `(l - 27) + 27`, and both definitions compute on it.

## Main results

* `opLeaves_of_le` (scope: all even fields, profiles, tables, all `β`, all `l ≥ 27`): the
  exact leaf `l` is the zero row.
* `OperatorKernel.leaf_of_le` (scope: all program records, nodes and fields, all `l ≥ 27`):
  the leaf `l` of the program is `0`.

## Relations

`opLeaves` (`Exact/InverseResidual/OperatorRowsNear.lean`); `OperatorKernel.leaf`, `leafList`,
`profLeaves` (`Exact/InverseResidual/OperatorRowPrograms.lean`). They are the hypotheses
`hexact` and `hleaf` of `November.opRowsNear_of_leafRecords`
(`ExactCert/OperatorRows/RowsNear.lean`).

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)

/-- **The exact leaves past the 27th are zero**: for `l ≥ 27` the exact leaf `l` of the row
expressions is the zero row, the last case of the definition. -/
theorem opLeaves_of_le {M L N K Kt : ℕ} (B : DecayingCoefficients M L)
    (A : CandidateCoefficients N K) (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) (β : ℝ) {l : ℕ}
    (h : 27 ≤ l) : opLeaves B A c β l = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- **The leaves of a program past the 27th are zero**: for `l ≥ 27` the leaf `l` of the field
`j` at the node `a` is `0`, the default of the list of the 27 leaves. -/
theorem OperatorKernel.leaf_of_le (K : OperatorKernel) (a j : ℕ) {l : ℕ} (h : 27 ≤ l) :
    K.leaf a j l = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

end NavierStokes.Nonuniqueness.Exact.InverseResidual
