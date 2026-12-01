/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params

/-!
# Rows `252` to `308` of the factor of the odd certificate of (4.75)

## Motivation

Do the rows `252` to `308` of the stored factor satisfy the row test of the packed `LDLᵀ`
certificate?

## The idea

For each row the kernel checks the guards of the matrix and of the factor, the zero slots above
the diagonal, and that the residual of the row against the products of the earlier rows fits its
guard.

## Main results

* `oddK6_rows_02` (one example).

## Relations

`ldltRowCheck` (SymLean), `oddK6Mrow`, `oddK6Params` (`K6Params.lean`), `oddK6U` (`K6U.lean`).
`K6.lean` collects the rows.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The row checks of the rows `252 + i`, `i < 57`. -/
theorem oddK6_rows_02 : ∀ i : Fin 57,
    ldltRowCheck oddK6Params oddK6Mrow oddK6U.getNat (fun _ ↦ 1) (252 + i.val) = true := by
  cega [fast, batch := 57]

end NavierStokes.Nonuniqueness.Exact.November
