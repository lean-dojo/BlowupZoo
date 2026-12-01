/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs

/-!
# The angular families of the November compensation matrix

## Motivation

The tile program of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63)
reads from the compensation matrix only the angular family of each of its six entries. Which
families does the November `Q` have, in a form that compiled code can read?

## The idea

The expansion `compensation` holds real coefficients and cannot be compiled. Its families are
the table of p. 61, written here once more as a constant that can.

## Main results

* `angular`: the families of the November `Q` (a definition; one example).

## Relations

`compensation` is `Exact/Compensation/November.lean`, and `compensation_angular` in
`Radial.lean` says that its families are `angular`. The tiles of the two sectors use `angular`.
Level 8's March matrix has `sin((2l+2)θ)` in the entry `Q₂₃`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact

/-- The angular families of the six entries `11, 12, 13, 22, 23, 33` of the November `Q`:
`cos(2lθ)`, `sin((2l+2)θ)`, `sin((2l+1)θ)`, `cos(2lθ)`, `cos((2l+1)θ)`, `cos(2lθ)` (p. 61). -/
def angular : Fin 6 → TrigFamily :=
  ![.cosEven, .sinEven, .sinOdd, .cosEven, .cosOdd, .cosEven]

end NavierStokes.Nonuniqueness.Exact.November
