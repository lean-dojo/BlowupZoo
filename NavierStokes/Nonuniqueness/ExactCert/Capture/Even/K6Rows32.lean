/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows28
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params

/-!
# Rows `1006` to `1021` of the factor of the even certificate of (4.74)

## Motivation

Do the rows `1006` to `1021` of the stored factor satisfy the row test of the packed `LDLᵀ`
certificate?

## The idea

For each row the kernel checks the guards of the matrix and of the factor, the zero slots above
the diagonal, and that the residual of the row against the products of the earlier rows fits its
guard.

## Main results

* `evenK6_rows_32` (one example).

## Relations

`ldltRowCheck` (SymLean), `evenK6Mrow`, `evenK6Params` (`K6Params.lean`), `evenK6U` (`K6U.lean`).
`K6.lean` collects the rows. The import of an earlier shard only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The row checks of the rows `1006 + i`, `i < 16`. -/
theorem evenK6_rows_32 : ∀ i : Fin 16,
    ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) (1006 + i.val) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Exact.November
