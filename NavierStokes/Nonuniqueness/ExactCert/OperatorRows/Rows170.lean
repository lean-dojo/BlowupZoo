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
# The rows `1360` to `1367` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1360` to `1367` add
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

* `opRowBatch170`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1360` to `opRowSums1367`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1360_check` to `opRowSums1367_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1360` to `1367`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch170 : ℕ :=
  computed_nat% (opRowBatchAt 1360 8)

/-- The stored value of the row `1360`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1360 : ℕ := slot (256 * 54) 0 opRowBatch170

/-- The row `1360` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1360_check : opRowCheckAt 1360 opRowSums1360 = true := by
  cega

/-- The stored value of the row `1361`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1361 : ℕ := slot (256 * 54) 1 opRowBatch170

/-- The row `1361` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1361_check : opRowCheckAt 1361 opRowSums1361 = true := by
  cega

/-- The stored value of the row `1362`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1362 : ℕ := slot (256 * 54) 2 opRowBatch170

/-- The row `1362` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1362_check : opRowCheckAt 1362 opRowSums1362 = true := by
  cega

/-- The stored value of the row `1363`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1363 : ℕ := slot (256 * 54) 3 opRowBatch170

/-- The row `1363` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1363_check : opRowCheckAt 1363 opRowSums1363 = true := by
  cega

/-- The stored value of the row `1364`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1364 : ℕ := slot (256 * 54) 4 opRowBatch170

/-- The row `1364` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1364_check : opRowCheckAt 1364 opRowSums1364 = true := by
  cega

/-- The stored value of the row `1365`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1365 : ℕ := slot (256 * 54) 5 opRowBatch170

/-- The row `1365` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1365_check : opRowCheckAt 1365 opRowSums1365 = true := by
  cega

/-- The stored value of the row `1366`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1366 : ℕ := slot (256 * 54) 6 opRowBatch170

/-- The row `1366` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1366_check : opRowCheckAt 1366 opRowSums1366 = true := by
  cega

/-- The stored value of the row `1367`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1367 : ℕ := slot (256 * 54) 7 opRowBatch170

/-- The row `1367` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1367_check : opRowCheckAt 1367 opRowSums1367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
