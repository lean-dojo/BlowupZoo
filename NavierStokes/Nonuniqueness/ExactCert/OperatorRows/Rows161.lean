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
# The rows `1288` to `1295` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1288` to `1295` add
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

* `opRowBatch161`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1288` to `opRowSums1295`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1288_check` to `opRowSums1295_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1288` to `1295`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch161 : ℕ :=
  computed_nat% (opRowBatchAt 1288 8)

/-- The stored value of the row `1288`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1288 : ℕ := slot (256 * 54) 0 opRowBatch161

/-- The row `1288` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1288_check : opRowCheckAt 1288 opRowSums1288 = true := by
  cega

/-- The stored value of the row `1289`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1289 : ℕ := slot (256 * 54) 1 opRowBatch161

/-- The row `1289` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1289_check : opRowCheckAt 1289 opRowSums1289 = true := by
  cega

/-- The stored value of the row `1290`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1290 : ℕ := slot (256 * 54) 2 opRowBatch161

/-- The row `1290` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1290_check : opRowCheckAt 1290 opRowSums1290 = true := by
  cega

/-- The stored value of the row `1291`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1291 : ℕ := slot (256 * 54) 3 opRowBatch161

/-- The row `1291` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1291_check : opRowCheckAt 1291 opRowSums1291 = true := by
  cega

/-- The stored value of the row `1292`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1292 : ℕ := slot (256 * 54) 4 opRowBatch161

/-- The row `1292` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1292_check : opRowCheckAt 1292 opRowSums1292 = true := by
  cega

/-- The stored value of the row `1293`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1293 : ℕ := slot (256 * 54) 5 opRowBatch161

/-- The row `1293` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1293_check : opRowCheckAt 1293 opRowSums1293 = true := by
  cega

/-- The stored value of the row `1294`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1294 : ℕ := slot (256 * 54) 6 opRowBatch161

/-- The row `1294` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1294_check : opRowCheckAt 1294 opRowSums1294 = true := by
  cega

/-- The stored value of the row `1295`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1295 : ℕ := slot (256 * 54) 7 opRowBatch161

/-- The row `1295` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1295_check : opRowCheckAt 1295 opRowSums1295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
