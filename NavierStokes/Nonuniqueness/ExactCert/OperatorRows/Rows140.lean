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
# The rows `1120` to `1127` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1120` to `1127` add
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

* `opRowBatch140`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1120` to `opRowSums1127`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1120_check` to `opRowSums1127_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1120` to `1127`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch140 : ℕ :=
  computed_nat% (opRowBatchAt 1120 8)

/-- The stored value of the row `1120`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1120 : ℕ := slot (256 * 54) 0 opRowBatch140

/-- The row `1120` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1120_check : opRowCheckAt 1120 opRowSums1120 = true := by
  cega

/-- The stored value of the row `1121`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1121 : ℕ := slot (256 * 54) 1 opRowBatch140

/-- The row `1121` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1121_check : opRowCheckAt 1121 opRowSums1121 = true := by
  cega

/-- The stored value of the row `1122`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1122 : ℕ := slot (256 * 54) 2 opRowBatch140

/-- The row `1122` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1122_check : opRowCheckAt 1122 opRowSums1122 = true := by
  cega

/-- The stored value of the row `1123`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1123 : ℕ := slot (256 * 54) 3 opRowBatch140

/-- The row `1123` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1123_check : opRowCheckAt 1123 opRowSums1123 = true := by
  cega

/-- The stored value of the row `1124`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1124 : ℕ := slot (256 * 54) 4 opRowBatch140

/-- The row `1124` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1124_check : opRowCheckAt 1124 opRowSums1124 = true := by
  cega

/-- The stored value of the row `1125`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1125 : ℕ := slot (256 * 54) 5 opRowBatch140

/-- The row `1125` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1125_check : opRowCheckAt 1125 opRowSums1125 = true := by
  cega

/-- The stored value of the row `1126`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1126 : ℕ := slot (256 * 54) 6 opRowBatch140

/-- The row `1126` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1126_check : opRowCheckAt 1126 opRowSums1126 = true := by
  cega

/-- The stored value of the row `1127`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1127 : ℕ := slot (256 * 54) 7 opRowBatch140

/-- The row `1127` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1127_check : opRowCheckAt 1127 opRowSums1127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
