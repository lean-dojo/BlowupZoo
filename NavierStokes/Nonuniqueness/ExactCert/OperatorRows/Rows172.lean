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
# The rows `1376` to `1383` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1376` to `1383` add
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

* `opRowBatch172`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1376` to `opRowSums1383`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1376_check` to `opRowSums1383_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1376` to `1383`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch172 : ℕ :=
  computed_nat% (opRowBatchAt 1376 8)

/-- The stored value of the row `1376`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1376 : ℕ := slot (256 * 54) 0 opRowBatch172

/-- The row `1376` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1376_check : opRowCheckAt 1376 opRowSums1376 = true := by
  cega

/-- The stored value of the row `1377`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1377 : ℕ := slot (256 * 54) 1 opRowBatch172

/-- The row `1377` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1377_check : opRowCheckAt 1377 opRowSums1377 = true := by
  cega

/-- The stored value of the row `1378`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1378 : ℕ := slot (256 * 54) 2 opRowBatch172

/-- The row `1378` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1378_check : opRowCheckAt 1378 opRowSums1378 = true := by
  cega

/-- The stored value of the row `1379`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1379 : ℕ := slot (256 * 54) 3 opRowBatch172

/-- The row `1379` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1379_check : opRowCheckAt 1379 opRowSums1379 = true := by
  cega

/-- The stored value of the row `1380`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1380 : ℕ := slot (256 * 54) 4 opRowBatch172

/-- The row `1380` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1380_check : opRowCheckAt 1380 opRowSums1380 = true := by
  cega

/-- The stored value of the row `1381`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1381 : ℕ := slot (256 * 54) 5 opRowBatch172

/-- The row `1381` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1381_check : opRowCheckAt 1381 opRowSums1381 = true := by
  cega

/-- The stored value of the row `1382`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1382 : ℕ := slot (256 * 54) 6 opRowBatch172

/-- The row `1382` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1382_check : opRowCheckAt 1382 opRowSums1382 = true := by
  cega

/-- The stored value of the row `1383`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1383 : ℕ := slot (256 * 54) 7 opRowBatch172

/-- The row `1383` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1383_check : opRowCheckAt 1383 opRowSums1383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
