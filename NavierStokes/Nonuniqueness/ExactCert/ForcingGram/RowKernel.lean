/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLam
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Moment

/-!
# The check and the stored value of a forcing row, for the stored literals

## Motivation

The check of a row of the Gram matrix of the fields `F_j^U` of (4.83) takes the literals of the
coefficient rows of the odd class and of the moment row as arguments
(`Exact/Transport/NovemberPrograms.lean`). Which check do the row modules run?

## The idea

The check and the producer of the stored value with the literals `forcingLamLit` and
`forcingMomentLit`. This module has definitions only, so that a change in a proof does not make
the kernel repeat a row.

## Main results

Definitions only (one example, the November data).

* `forcingRowCheckAt a S`: the check of the row of the node `a` against the stored value `S`.
* `forcingRowSumsAt a`: the stored value of the row, for compiled code.

## Relations

`forcingRowCheckOf`, `forcingRowSumsOf` are those of `Exact/Transport/NovemberPrograms.lean`. The
rows are `Rows000.lean` to `Rows151.lean`; the literals are checked in `MomentCheck.lean`
and `OddLamChecks.lean`.

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The check of the row of the node `a` of the mesh `1212` against the stored value `S`, with
the stored literals. -/
def forcingRowCheckAt (a S : ℕ) : Bool := forcingRowCheckOf forcingLamLit forcingMomentLit a S

/-- The stored value of the row of the node `a` of the mesh `1212`, with the stored literals.
Compiled code computes it; it proves nothing. -/
def forcingRowSumsAt (a : ℕ) : ℕ := forcingRowSumsOf forcingLamLit forcingMomentLit a

end NavierStokes.Nonuniqueness.Exact.November
