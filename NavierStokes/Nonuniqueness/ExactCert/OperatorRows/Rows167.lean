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
# The rows `1336` to `1343` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1336` to `1343` add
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

* `opRowBatch167`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1336` to `opRowSums1343`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1336_check` to `opRowSums1343_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1336` to `1343`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch167 : ℕ :=
  computed_nat% (opRowBatchAt 1336 8)

/-- The stored value of the row `1336`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1336 : ℕ := slot (256 * 54) 0 opRowBatch167

/-- The row `1336` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1336_check : opRowCheckAt 1336 opRowSums1336 = true := by
  cega

/-- The stored value of the row `1337`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1337 : ℕ := slot (256 * 54) 1 opRowBatch167

/-- The row `1337` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1337_check : opRowCheckAt 1337 opRowSums1337 = true := by
  cega

/-- The stored value of the row `1338`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1338 : ℕ := slot (256 * 54) 2 opRowBatch167

/-- The row `1338` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1338_check : opRowCheckAt 1338 opRowSums1338 = true := by
  cega

/-- The stored value of the row `1339`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1339 : ℕ := slot (256 * 54) 3 opRowBatch167

/-- The row `1339` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1339_check : opRowCheckAt 1339 opRowSums1339 = true := by
  cega

/-- The stored value of the row `1340`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1340 : ℕ := slot (256 * 54) 4 opRowBatch167

/-- The row `1340` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1340_check : opRowCheckAt 1340 opRowSums1340 = true := by
  cega

/-- The stored value of the row `1341`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1341 : ℕ := slot (256 * 54) 5 opRowBatch167

/-- The row `1341` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1341_check : opRowCheckAt 1341 opRowSums1341 = true := by
  cega

/-- The stored value of the row `1342`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1342 : ℕ := slot (256 * 54) 6 opRowBatch167

/-- The row `1342` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1342_check : opRowCheckAt 1342 opRowSums1342 = true := by
  cega

/-- The stored value of the row `1343`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1343 : ℕ := slot (256 * 54) 7 opRowBatch167

/-- The row `1343` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1343_check : opRowCheckAt 1343 opRowSums1343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
