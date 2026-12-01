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
# The rows `1400` to `1407` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1400` to `1407` add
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

* `opRowBatch175`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1400` to `opRowSums1407`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1400_check` to `opRowSums1407_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1400` to `1407`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch175 : ℕ :=
  computed_nat% (opRowBatchAt 1400 8)

/-- The stored value of the row `1400`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1400 : ℕ := slot (256 * 54) 0 opRowBatch175

/-- The row `1400` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1400_check : opRowCheckAt 1400 opRowSums1400 = true := by
  cega

/-- The stored value of the row `1401`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1401 : ℕ := slot (256 * 54) 1 opRowBatch175

/-- The row `1401` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1401_check : opRowCheckAt 1401 opRowSums1401 = true := by
  cega

/-- The stored value of the row `1402`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1402 : ℕ := slot (256 * 54) 2 opRowBatch175

/-- The row `1402` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1402_check : opRowCheckAt 1402 opRowSums1402 = true := by
  cega

/-- The stored value of the row `1403`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1403 : ℕ := slot (256 * 54) 3 opRowBatch175

/-- The row `1403` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1403_check : opRowCheckAt 1403 opRowSums1403 = true := by
  cega

/-- The stored value of the row `1404`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1404 : ℕ := slot (256 * 54) 4 opRowBatch175

/-- The row `1404` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1404_check : opRowCheckAt 1404 opRowSums1404 = true := by
  cega

/-- The stored value of the row `1405`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1405 : ℕ := slot (256 * 54) 5 opRowBatch175

/-- The row `1405` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1405_check : opRowCheckAt 1405 opRowSums1405 = true := by
  cega

/-- The stored value of the row `1406`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1406 : ℕ := slot (256 * 54) 6 opRowBatch175

/-- The row `1406` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1406_check : opRowCheckAt 1406 opRowSums1406 = true := by
  cega

/-- The stored value of the row `1407`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1407 : ℕ := slot (256 * 54) 7 opRowBatch175

/-- The row `1407` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1407_check : opRowCheckAt 1407 opRowSums1407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
