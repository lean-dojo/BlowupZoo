/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# The numbers of a first stage of a stored odd field: two families in one sum, and a stencil

## Motivation

A first stage of a row program sums data rows against integer numbers that stand for a family
of modes at a node. A stored odd field of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5)
has two families in one array: column `0` in `cos ((2m+1)β)`, the other columns in
`sin ((2m+2)β)`. Its polar array is not stored: it is a three-term stencil of the radial one.
Which numbers does one sum over the radial rows take, so that it gives both families, and the
polar component from the radial rows?

## The idea

The first stage of the stored odd layout runs over `2M` terms: the terms `k < M` carry the
columns `l ≥ 1` of the radial row `k`, the terms `k ≥ M` the column `0` of the row `k - M`
(`OddFields.stageData`). `mergedCoef` gives the term `k` the number of the family of its
columns.

A sum of a stencil of the data against a family is the sum of the data against the transposed
stencil of the family. `stencilCoef` is the transposed three-term stencil
`w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` on biased numbers, with a pad that keeps the
subtraction in the natural numbers. When `w₀ + wp i - wm i` does not depend on `i`, the result
has one bias again, so one sum serves all rows.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a row of a program.

## Main results

Definitions only (scope: all numbers).

* `mergedCoef M cE cO`: the number of the term `k` of a merged first stage.
* `stencilCoef w₀ wp wm c z pad`: the number of the transposed stencil at the index `i`.

## Relations

`OddFields.stageData`, `stageCount` (`Exact/OddFields/StagePrograms.lean`) give the data rows
of the merged sum. `polTransposed` (`Exact/InverseResidual/OperatorRowPrograms.lean`) is the
stencil of a profile, the case `w₀ = 3`, `wp i = i + 1`, `wm i = i`; `OddFields.divergenceCoef`
(`Exact/OddFields/StagePrograms.lean`) is the stencil of the values of the two families of a
stored odd field, formed from words. The statements about these definitions are in
`StageModes.lean` of this folder.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

/-- The number of the term `k` of a merged first stage of a stored odd field with `M` radial
modes: the number `cE k` of the family of the columns `l ≥ 1` for `k < M`, the number
`cO (k - M)` of the family of column `0` after that. -/
def mergedCoef (M : ℕ) (cE cO : ℕ → ℕ) (k : ℕ) : ℕ := cond (Nat.blt k M) (cE k) (cO (Nat.sub k M))

/-- The number of the transposed stencil `w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` of a family with
the biased numbers `c`. The number `z` stands for the index `-1`, and `pad` keeps the
subtraction in `ℕ`. If the numbers `c` have the bias `α`, `z = α` and `w₀ + wp i - wm i = b`, the
result has the bias `b α + pad`. -/
def stencilCoef (w₀ : ℕ) (wp wm : ℕ → ℕ) (c : ℕ → ℕ) (z pad i : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul w₀ (c i)) (Nat.mul (wp i) (c (Nat.add i 1)))) pad)
    (Nat.mul (wm i) (cond (Nat.beq i 0) z (c (Nat.sub i 1))))

end NavierStokes.Nonuniqueness.Exact.OddPrograms
