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
# The rows `1272` to `1279` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1272` to `1279` add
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

* `opRowBatch159`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1272` to `opRowSums1279`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1272_check` to `opRowSums1279_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1272` to `1279`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch159 : ℕ :=
  computed_nat% (opRowBatchAt 1272 8)

/-- The stored value of the row `1272`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1272 : ℕ := slot (256 * 54) 0 opRowBatch159

/-- The row `1272` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1272_check : opRowCheckAt 1272 opRowSums1272 = true := by
  cega

/-- The stored value of the row `1273`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1273 : ℕ := slot (256 * 54) 1 opRowBatch159

/-- The row `1273` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1273_check : opRowCheckAt 1273 opRowSums1273 = true := by
  cega

/-- The stored value of the row `1274`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1274 : ℕ := slot (256 * 54) 2 opRowBatch159

/-- The row `1274` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1274_check : opRowCheckAt 1274 opRowSums1274 = true := by
  cega

/-- The stored value of the row `1275`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1275 : ℕ := slot (256 * 54) 3 opRowBatch159

/-- The row `1275` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1275_check : opRowCheckAt 1275 opRowSums1275 = true := by
  cega

/-- The stored value of the row `1276`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1276 : ℕ := slot (256 * 54) 4 opRowBatch159

/-- The row `1276` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1276_check : opRowCheckAt 1276 opRowSums1276 = true := by
  cega

/-- The stored value of the row `1277`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1277 : ℕ := slot (256 * 54) 5 opRowBatch159

/-- The row `1277` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1277_check : opRowCheckAt 1277 opRowSums1277 = true := by
  cega

/-- The stored value of the row `1278`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1278 : ℕ := slot (256 * 54) 6 opRowBatch159

/-- The row `1278` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1278_check : opRowCheckAt 1278 opRowSums1278 = true := by
  cega

/-- The stored value of the row `1279`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1279 : ℕ := slot (256 * 54) 7 opRowBatch159

/-- The row `1279` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1279_check : opRowCheckAt 1279 opRowSums1279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
