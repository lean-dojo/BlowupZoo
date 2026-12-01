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
# The rows `1320` to `1327` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1320` to `1327` add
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

* `opRowBatch165`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1320` to `opRowSums1327`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1320_check` to `opRowSums1327_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1320` to `1327`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch165 : ℕ :=
  computed_nat% (opRowBatchAt 1320 8)

/-- The stored value of the row `1320`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1320 : ℕ := slot (256 * 54) 0 opRowBatch165

/-- The row `1320` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1320_check : opRowCheckAt 1320 opRowSums1320 = true := by
  cega

/-- The stored value of the row `1321`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1321 : ℕ := slot (256 * 54) 1 opRowBatch165

/-- The row `1321` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1321_check : opRowCheckAt 1321 opRowSums1321 = true := by
  cega

/-- The stored value of the row `1322`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1322 : ℕ := slot (256 * 54) 2 opRowBatch165

/-- The row `1322` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1322_check : opRowCheckAt 1322 opRowSums1322 = true := by
  cega

/-- The stored value of the row `1323`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1323 : ℕ := slot (256 * 54) 3 opRowBatch165

/-- The row `1323` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1323_check : opRowCheckAt 1323 opRowSums1323 = true := by
  cega

/-- The stored value of the row `1324`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1324 : ℕ := slot (256 * 54) 4 opRowBatch165

/-- The row `1324` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1324_check : opRowCheckAt 1324 opRowSums1324 = true := by
  cega

/-- The stored value of the row `1325`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1325 : ℕ := slot (256 * 54) 5 opRowBatch165

/-- The row `1325` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1325_check : opRowCheckAt 1325 opRowSums1325 = true := by
  cega

/-- The stored value of the row `1326`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1326 : ℕ := slot (256 * 54) 6 opRowBatch165

/-- The row `1326` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1326_check : opRowCheckAt 1326 opRowSums1326 = true := by
  cega

/-- The stored value of the row `1327`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1327 : ℕ := slot (256 * 54) 7 opRowBatch165

/-- The row `1327` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1327_check : opRowCheckAt 1327 opRowSums1327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
