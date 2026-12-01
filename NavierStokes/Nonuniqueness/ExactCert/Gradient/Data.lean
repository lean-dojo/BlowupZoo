/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# The tested rows and the node bounds of the gradient certificate

## Motivation

Which rows of the grid are tested for each of the 18 even inverse fields of the November data, and
against which bound?

## The idea

Two lists. Field `j` is tested on the rows `β = stride j · a · π / 2820` and at all 613 nodes
`θ = b π / 1224` of each row. The bound `sigma j` is the largest Frobenius norm of the gradient at
these nodes in the units of the node program, `2^60 · 8 · 22`, found in floating point and raised by
the factor `1 + 2⁻²⁰`. The kernel checks it at every node, so a bound that is too small fails the
build.

## Main results

* `stride`, `sigma` (one example, the November data): the two lists.

## Relations

`Checks.lean` has the row test `fieldRowCheck` that reads them. `Sound.lean` turns the passing tests
into (4.86). Level 8 keeps such node bounds per band (`FiniteRank.EvenOp.field00Sigmas`).

## What stays open

Nothing is proved in this module. Written by `Computation/Exact/generate-gradient.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Gradient

/-- The stride in `β` of the tested rows of field `j`: the rows `stride j * a` of the mesh `1410`
are tested. -/
def stride (j : ℕ) : ℕ :=
  [1, 2, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3].getD j 1

/-- The target of the node tests of field `j`: the sum of the nine squared entries of the node
matrix is at most `sigma j ^ 2` at every tested node. -/
def sigma (j : ℕ) : ℕ :=
  [47752498358257991681, 7678980209591494657, 4321724542951440385, 4772302405534702593,
  6542943201468605441, 6838202107408999425, 8056884610886801409, 8843831031639003137,
  8095805039642347521, 8806322728246436865, 10132766268824688641, 9654159125135185921,
  7878716127229048833, 2644756077953314817, 9396833703466076161, 9688708835556671489,
  9581273203521441793, 1576142339720878849].getD j 0

end NavierStokes.Nonuniqueness.Exact.Gradient
