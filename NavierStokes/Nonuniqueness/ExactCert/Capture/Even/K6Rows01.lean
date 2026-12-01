/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params

/-!
# Rows `178` to `251` of the factor of the even certificate of (4.74)

## Motivation

Do the rows `178` to `251` of the stored factor satisfy the row test of the packed `LDLᵀ`
certificate?

## The idea

For each row the kernel checks the guards of the matrix and of the factor, the zero slots above
the diagonal, and that the residual of the row against the products of the earlier rows fits its
guard.

## Main results

* `evenK6_rows_01` (one example).

## Relations

`ldltRowCheck` (SymLean), `evenK6Mrow`, `evenK6Params` (`K6Params.lean`), `evenK6U` (`K6U.lean`).
`K6.lean` collects the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The row checks of the rows `178 + i`, `i < 74`. -/
theorem evenK6_rows_01 : ∀ i : Fin 74,
    ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) (178 + i.val) = true := by
  cega [fast, batch := 74]

end NavierStokes.Nonuniqueness.Exact.November
