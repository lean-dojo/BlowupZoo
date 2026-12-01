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
# The rows `1296` to `1303` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1296` to `1303` add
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

* `opRowBatch162`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1296` to `opRowSums1303`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1296_check` to `opRowSums1303_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1296` to `1303`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch162 : ℕ :=
  computed_nat% (opRowBatchAt 1296 8)

/-- The stored value of the row `1296`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1296 : ℕ := slot (256 * 54) 0 opRowBatch162

/-- The row `1296` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1296_check : opRowCheckAt 1296 opRowSums1296 = true := by
  cega

/-- The stored value of the row `1297`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1297 : ℕ := slot (256 * 54) 1 opRowBatch162

/-- The row `1297` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1297_check : opRowCheckAt 1297 opRowSums1297 = true := by
  cega

/-- The stored value of the row `1298`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1298 : ℕ := slot (256 * 54) 2 opRowBatch162

/-- The row `1298` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1298_check : opRowCheckAt 1298 opRowSums1298 = true := by
  cega

/-- The stored value of the row `1299`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1299 : ℕ := slot (256 * 54) 3 opRowBatch162

/-- The row `1299` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1299_check : opRowCheckAt 1299 opRowSums1299 = true := by
  cega

/-- The stored value of the row `1300`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1300 : ℕ := slot (256 * 54) 4 opRowBatch162

/-- The row `1300` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1300_check : opRowCheckAt 1300 opRowSums1300 = true := by
  cega

/-- The stored value of the row `1301`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1301 : ℕ := slot (256 * 54) 5 opRowBatch162

/-- The row `1301` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1301_check : opRowCheckAt 1301 opRowSums1301 = true := by
  cega

/-- The stored value of the row `1302`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1302 : ℕ := slot (256 * 54) 6 opRowBatch162

/-- The row `1302` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1302_check : opRowCheckAt 1302 opRowSums1302 = true := by
  cega

/-- The stored value of the row `1303`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1303 : ℕ := slot (256 * 54) 7 opRowBatch162

/-- The row `1303` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1303_check : opRowCheckAt 1303 opRowSums1303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
