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
# The rows `1344` to `1351` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1344` to `1351` add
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

* `opRowBatch168`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1344` to `opRowSums1351`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1344_check` to `opRowSums1351_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1344` to `1351`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch168 : ℕ :=
  computed_nat% (opRowBatchAt 1344 8)

/-- The stored value of the row `1344`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1344 : ℕ := slot (256 * 54) 0 opRowBatch168

/-- The row `1344` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1344_check : opRowCheckAt 1344 opRowSums1344 = true := by
  cega

/-- The stored value of the row `1345`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1345 : ℕ := slot (256 * 54) 1 opRowBatch168

/-- The row `1345` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1345_check : opRowCheckAt 1345 opRowSums1345 = true := by
  cega

/-- The stored value of the row `1346`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1346 : ℕ := slot (256 * 54) 2 opRowBatch168

/-- The row `1346` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1346_check : opRowCheckAt 1346 opRowSums1346 = true := by
  cega

/-- The stored value of the row `1347`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1347 : ℕ := slot (256 * 54) 3 opRowBatch168

/-- The row `1347` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1347_check : opRowCheckAt 1347 opRowSums1347 = true := by
  cega

/-- The stored value of the row `1348`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1348 : ℕ := slot (256 * 54) 4 opRowBatch168

/-- The row `1348` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1348_check : opRowCheckAt 1348 opRowSums1348 = true := by
  cega

/-- The stored value of the row `1349`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1349 : ℕ := slot (256 * 54) 5 opRowBatch168

/-- The row `1349` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1349_check : opRowCheckAt 1349 opRowSums1349 = true := by
  cega

/-- The stored value of the row `1350`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1350 : ℕ := slot (256 * 54) 6 opRowBatch168

/-- The row `1350` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1350_check : opRowCheckAt 1350 opRowSums1350 = true := by
  cega

/-- The stored value of the row `1351`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1351 : ℕ := slot (256 * 54) 7 opRowBatch168

/-- The row `1351` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1351_check : opRowCheckAt 1351 opRowSums1351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
