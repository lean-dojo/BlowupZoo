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
# The rows `1304` to `1311` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1304` to `1311` add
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

* `opRowBatch163`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1304` to `opRowSums1311`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1304_check` to `opRowSums1311_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1304` to `1311`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch163 : ℕ :=
  computed_nat% (opRowBatchAt 1304 8)

/-- The stored value of the row `1304`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1304 : ℕ := slot (256 * 54) 0 opRowBatch163

/-- The row `1304` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1304_check : opRowCheckAt 1304 opRowSums1304 = true := by
  cega

/-- The stored value of the row `1305`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1305 : ℕ := slot (256 * 54) 1 opRowBatch163

/-- The row `1305` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1305_check : opRowCheckAt 1305 opRowSums1305 = true := by
  cega

/-- The stored value of the row `1306`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1306 : ℕ := slot (256 * 54) 2 opRowBatch163

/-- The row `1306` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1306_check : opRowCheckAt 1306 opRowSums1306 = true := by
  cega

/-- The stored value of the row `1307`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1307 : ℕ := slot (256 * 54) 3 opRowBatch163

/-- The row `1307` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1307_check : opRowCheckAt 1307 opRowSums1307 = true := by
  cega

/-- The stored value of the row `1308`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1308 : ℕ := slot (256 * 54) 4 opRowBatch163

/-- The row `1308` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1308_check : opRowCheckAt 1308 opRowSums1308 = true := by
  cega

/-- The stored value of the row `1309`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1309 : ℕ := slot (256 * 54) 5 opRowBatch163

/-- The row `1309` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1309_check : opRowCheckAt 1309 opRowSums1309 = true := by
  cega

/-- The stored value of the row `1310`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1310 : ℕ := slot (256 * 54) 6 opRowBatch163

/-- The row `1310` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1310_check : opRowCheckAt 1310 opRowSums1310 = true := by
  cega

/-- The stored value of the row `1311`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1311 : ℕ := slot (256 * 54) 7 opRowBatch163

/-- The row `1311` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1311_check : opRowCheckAt 1311 opRowSums1311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
