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
# The rows `392` to `399` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `392` to `399` add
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

* `opRowBatch049`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0392` to `opRowSums0399`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0392_check` to `opRowSums0399_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `392` to `399`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch049 : ℕ :=
  computed_nat% (opRowBatchAt 392 8)

/-- The stored value of the row `392`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0392 : ℕ := slot (256 * 54) 0 opRowBatch049

/-- The row `392` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0392_check : opRowCheckAt 392 opRowSums0392 = true := by
  cega

/-- The stored value of the row `393`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0393 : ℕ := slot (256 * 54) 1 opRowBatch049

/-- The row `393` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0393_check : opRowCheckAt 393 opRowSums0393 = true := by
  cega

/-- The stored value of the row `394`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0394 : ℕ := slot (256 * 54) 2 opRowBatch049

/-- The row `394` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0394_check : opRowCheckAt 394 opRowSums0394 = true := by
  cega

/-- The stored value of the row `395`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0395 : ℕ := slot (256 * 54) 3 opRowBatch049

/-- The row `395` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0395_check : opRowCheckAt 395 opRowSums0395 = true := by
  cega

/-- The stored value of the row `396`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0396 : ℕ := slot (256 * 54) 4 opRowBatch049

/-- The row `396` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0396_check : opRowCheckAt 396 opRowSums0396 = true := by
  cega

/-- The stored value of the row `397`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0397 : ℕ := slot (256 * 54) 5 opRowBatch049

/-- The row `397` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0397_check : opRowCheckAt 397 opRowSums0397 = true := by
  cega

/-- The stored value of the row `398`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0398 : ℕ := slot (256 * 54) 6 opRowBatch049

/-- The row `398` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0398_check : opRowCheckAt 398 opRowSums0398 = true := by
  cega

/-- The stored value of the row `399`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0399 : ℕ := slot (256 * 54) 7 opRowBatch049

/-- The row `399` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0399_check : opRowCheckAt 399 opRowSums0399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
