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
# The rows `1056` to `1063` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1056` to `1063` add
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

* `opRowBatch132`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1056` to `opRowSums1063`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1056_check` to `opRowSums1063_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1056` to `1063`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch132 : ℕ :=
  computed_nat% (opRowBatchAt 1056 8)

/-- The stored value of the row `1056`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1056 : ℕ := slot (256 * 54) 0 opRowBatch132

/-- The row `1056` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1056_check : opRowCheckAt 1056 opRowSums1056 = true := by
  cega

/-- The stored value of the row `1057`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1057 : ℕ := slot (256 * 54) 1 opRowBatch132

/-- The row `1057` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1057_check : opRowCheckAt 1057 opRowSums1057 = true := by
  cega

/-- The stored value of the row `1058`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1058 : ℕ := slot (256 * 54) 2 opRowBatch132

/-- The row `1058` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1058_check : opRowCheckAt 1058 opRowSums1058 = true := by
  cega

/-- The stored value of the row `1059`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1059 : ℕ := slot (256 * 54) 3 opRowBatch132

/-- The row `1059` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1059_check : opRowCheckAt 1059 opRowSums1059 = true := by
  cega

/-- The stored value of the row `1060`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1060 : ℕ := slot (256 * 54) 4 opRowBatch132

/-- The row `1060` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1060_check : opRowCheckAt 1060 opRowSums1060 = true := by
  cega

/-- The stored value of the row `1061`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1061 : ℕ := slot (256 * 54) 5 opRowBatch132

/-- The row `1061` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1061_check : opRowCheckAt 1061 opRowSums1061 = true := by
  cega

/-- The stored value of the row `1062`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1062 : ℕ := slot (256 * 54) 6 opRowBatch132

/-- The row `1062` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1062_check : opRowCheckAt 1062 opRowSums1062 = true := by
  cega

/-- The stored value of the row `1063`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1063 : ℕ := slot (256 * 54) 7 opRowBatch132

/-- The row `1063` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1063_check : opRowCheckAt 1063 opRowSums1063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
