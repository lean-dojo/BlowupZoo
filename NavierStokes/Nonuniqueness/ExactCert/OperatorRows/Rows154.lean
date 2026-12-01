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
# The rows `1232` to `1239` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1232` to `1239` add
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

* `opRowBatch154`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1232` to `opRowSums1239`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1232_check` to `opRowSums1239_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1232` to `1239`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch154 : ℕ :=
  computed_nat% (opRowBatchAt 1232 8)

/-- The stored value of the row `1232`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1232 : ℕ := slot (256 * 54) 0 opRowBatch154

/-- The row `1232` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1232_check : opRowCheckAt 1232 opRowSums1232 = true := by
  cega

/-- The stored value of the row `1233`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1233 : ℕ := slot (256 * 54) 1 opRowBatch154

/-- The row `1233` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1233_check : opRowCheckAt 1233 opRowSums1233 = true := by
  cega

/-- The stored value of the row `1234`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1234 : ℕ := slot (256 * 54) 2 opRowBatch154

/-- The row `1234` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1234_check : opRowCheckAt 1234 opRowSums1234 = true := by
  cega

/-- The stored value of the row `1235`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1235 : ℕ := slot (256 * 54) 3 opRowBatch154

/-- The row `1235` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1235_check : opRowCheckAt 1235 opRowSums1235 = true := by
  cega

/-- The stored value of the row `1236`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1236 : ℕ := slot (256 * 54) 4 opRowBatch154

/-- The row `1236` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1236_check : opRowCheckAt 1236 opRowSums1236 = true := by
  cega

/-- The stored value of the row `1237`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1237 : ℕ := slot (256 * 54) 5 opRowBatch154

/-- The row `1237` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1237_check : opRowCheckAt 1237 opRowSums1237 = true := by
  cega

/-- The stored value of the row `1238`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1238 : ℕ := slot (256 * 54) 6 opRowBatch154

/-- The row `1238` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1238_check : opRowCheckAt 1238 opRowSums1238 = true := by
  cega

/-- The stored value of the row `1239`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1239 : ℕ := slot (256 * 54) 7 opRowBatch154

/-- The row `1239` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1239_check : opRowCheckAt 1239 opRowSums1239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
