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
# The rows `1000` to `1007` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1000` to `1007` add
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

* `opRowBatch125`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1000` to `opRowSums1007`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1000_check` to `opRowSums1007_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1000` to `1007`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch125 : ℕ :=
  computed_nat% (opRowBatchAt 1000 8)

/-- The stored value of the row `1000`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1000 : ℕ := slot (256 * 54) 0 opRowBatch125

/-- The row `1000` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1000_check : opRowCheckAt 1000 opRowSums1000 = true := by
  cega

/-- The stored value of the row `1001`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1001 : ℕ := slot (256 * 54) 1 opRowBatch125

/-- The row `1001` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1001_check : opRowCheckAt 1001 opRowSums1001 = true := by
  cega

/-- The stored value of the row `1002`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1002 : ℕ := slot (256 * 54) 2 opRowBatch125

/-- The row `1002` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1002_check : opRowCheckAt 1002 opRowSums1002 = true := by
  cega

/-- The stored value of the row `1003`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1003 : ℕ := slot (256 * 54) 3 opRowBatch125

/-- The row `1003` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1003_check : opRowCheckAt 1003 opRowSums1003 = true := by
  cega

/-- The stored value of the row `1004`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1004 : ℕ := slot (256 * 54) 4 opRowBatch125

/-- The row `1004` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1004_check : opRowCheckAt 1004 opRowSums1004 = true := by
  cega

/-- The stored value of the row `1005`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1005 : ℕ := slot (256 * 54) 5 opRowBatch125

/-- The row `1005` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1005_check : opRowCheckAt 1005 opRowSums1005 = true := by
  cega

/-- The stored value of the row `1006`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1006 : ℕ := slot (256 * 54) 6 opRowBatch125

/-- The row `1006` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1006_check : opRowCheckAt 1006 opRowSums1006 = true := by
  cega

/-- The stored value of the row `1007`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1007 : ℕ := slot (256 * 54) 7 opRowBatch125

/-- The row `1007` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1007_check : opRowCheckAt 1007 opRowSums1007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
