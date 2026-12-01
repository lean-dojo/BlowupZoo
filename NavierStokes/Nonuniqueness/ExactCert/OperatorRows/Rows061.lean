/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel

/-!
# The rows `488` to `495` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `488` to `495` add
to it?

## The idea

For each of these rows and each of the 18 fields the three forms of the row (velocity with
velocity, pressure with pressure, velocity with pressure), divided by `2^374` and rounded up,
are computed once by compiled code when this module is elaborated. Nothing is trusted in that
step: the kernel evaluates the rows itself, from the data rows of the fields and of the profile,
and checks that every form is at most `2^374` times its stored value and above `2^374` times
the stored value less one, and that every guard and every cap of the row passes. Each row is
one declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

All for one example, the November data.

* `opRowBatch061`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0488` to `opRowSums0495`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0488_check` to `opRowSums0495_check`: the rows pass `opRowCheckAt`.

## Relations

`opRowCheckAt` and `opRowSumsAt` are those of `RowKernel.lean`, for the program of
`Exact/InverseResidual/OperatorRowPrograms.lean` and the record of
`Exact/InverseResidual/NovemberOperator.lean`.

## What stays open

That a passed check bounds the three forms of the exact rows is not proved in this module;
`November.opRowBound_of_rowsNear` (`RowBound.lean`) and `November.opRowsNear`
(`EvenResidualBound.lean`) prove it.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored values of the rows `488` to `495`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch061 : ℕ :=
  computed_nat% (opRowBatchAt 488 8)

/-- The stored value of the row `488`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0488 : ℕ := slot (256 * 54) 0 opRowBatch061

/-- The row `488` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0488_check : opRowCheckAt 488 opRowSums0488 = true := by
  cega

/-- The stored value of the row `489`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0489 : ℕ := slot (256 * 54) 1 opRowBatch061

/-- The row `489` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0489_check : opRowCheckAt 489 opRowSums0489 = true := by
  cega

/-- The stored value of the row `490`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0490 : ℕ := slot (256 * 54) 2 opRowBatch061

/-- The row `490` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0490_check : opRowCheckAt 490 opRowSums0490 = true := by
  cega

/-- The stored value of the row `491`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0491 : ℕ := slot (256 * 54) 3 opRowBatch061

/-- The row `491` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0491_check : opRowCheckAt 491 opRowSums0491 = true := by
  cega

/-- The stored value of the row `492`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0492 : ℕ := slot (256 * 54) 4 opRowBatch061

/-- The row `492` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0492_check : opRowCheckAt 492 opRowSums0492 = true := by
  cega

/-- The stored value of the row `493`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0493 : ℕ := slot (256 * 54) 5 opRowBatch061

/-- The row `493` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0493_check : opRowCheckAt 493 opRowSums0493 = true := by
  cega

/-- The stored value of the row `494`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0494 : ℕ := slot (256 * 54) 6 opRowBatch061

/-- The row `494` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0494_check : opRowCheckAt 494 opRowSums0494 = true := by
  cega

/-- The stored value of the row `495`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0495 : ℕ := slot (256 * 54) 7 opRowBatch061

/-- The row `495` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0495_check : opRowCheckAt 495 opRowSums0495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
