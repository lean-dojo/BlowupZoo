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
# The rows `1392` to `1399` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1392` to `1399` add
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

* `opRowBatch174`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1392` to `opRowSums1399`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1392_check` to `opRowSums1399_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1392` to `1399`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch174 : ℕ :=
  computed_nat% (opRowBatchAt 1392 8)

/-- The stored value of the row `1392`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1392 : ℕ := slot (256 * 54) 0 opRowBatch174

/-- The row `1392` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1392_check : opRowCheckAt 1392 opRowSums1392 = true := by
  cega

/-- The stored value of the row `1393`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1393 : ℕ := slot (256 * 54) 1 opRowBatch174

/-- The row `1393` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1393_check : opRowCheckAt 1393 opRowSums1393 = true := by
  cega

/-- The stored value of the row `1394`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1394 : ℕ := slot (256 * 54) 2 opRowBatch174

/-- The row `1394` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1394_check : opRowCheckAt 1394 opRowSums1394 = true := by
  cega

/-- The stored value of the row `1395`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1395 : ℕ := slot (256 * 54) 3 opRowBatch174

/-- The row `1395` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1395_check : opRowCheckAt 1395 opRowSums1395 = true := by
  cega

/-- The stored value of the row `1396`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1396 : ℕ := slot (256 * 54) 4 opRowBatch174

/-- The row `1396` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1396_check : opRowCheckAt 1396 opRowSums1396 = true := by
  cega

/-- The stored value of the row `1397`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1397 : ℕ := slot (256 * 54) 5 opRowBatch174

/-- The row `1397` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1397_check : opRowCheckAt 1397 opRowSums1397 = true := by
  cega

/-- The stored value of the row `1398`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1398 : ℕ := slot (256 * 54) 6 opRowBatch174

/-- The row `1398` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1398_check : opRowCheckAt 1398 opRowSums1398 = true := by
  cega

/-- The stored value of the row `1399`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1399 : ℕ := slot (256 * 54) 7 opRowBatch174

/-- The row `1399` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1399_check : opRowCheckAt 1399 opRowSums1399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
