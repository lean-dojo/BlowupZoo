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
# The rows `1104` to `1111` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1104` to `1111` add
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

* `opRowBatch138`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1104` to `opRowSums1111`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1104_check` to `opRowSums1111_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1104` to `1111`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch138 : ℕ :=
  computed_nat% (opRowBatchAt 1104 8)

/-- The stored value of the row `1104`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1104 : ℕ := slot (256 * 54) 0 opRowBatch138

/-- The row `1104` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1104_check : opRowCheckAt 1104 opRowSums1104 = true := by
  cega

/-- The stored value of the row `1105`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1105 : ℕ := slot (256 * 54) 1 opRowBatch138

/-- The row `1105` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1105_check : opRowCheckAt 1105 opRowSums1105 = true := by
  cega

/-- The stored value of the row `1106`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1106 : ℕ := slot (256 * 54) 2 opRowBatch138

/-- The row `1106` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1106_check : opRowCheckAt 1106 opRowSums1106 = true := by
  cega

/-- The stored value of the row `1107`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1107 : ℕ := slot (256 * 54) 3 opRowBatch138

/-- The row `1107` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1107_check : opRowCheckAt 1107 opRowSums1107 = true := by
  cega

/-- The stored value of the row `1108`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1108 : ℕ := slot (256 * 54) 4 opRowBatch138

/-- The row `1108` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1108_check : opRowCheckAt 1108 opRowSums1108 = true := by
  cega

/-- The stored value of the row `1109`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1109 : ℕ := slot (256 * 54) 5 opRowBatch138

/-- The row `1109` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1109_check : opRowCheckAt 1109 opRowSums1109 = true := by
  cega

/-- The stored value of the row `1110`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1110 : ℕ := slot (256 * 54) 6 opRowBatch138

/-- The row `1110` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1110_check : opRowCheckAt 1110 opRowSums1110 = true := by
  cega

/-- The stored value of the row `1111`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1111 : ℕ := slot (256 * 54) 7 opRowBatch138

/-- The row `1111` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1111_check : opRowCheckAt 1111 opRowSums1111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
