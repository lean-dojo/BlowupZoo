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
# The rows `1096` to `1103` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1096` to `1103` add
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

* `opRowBatch137`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1096` to `opRowSums1103`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1096_check` to `opRowSums1103_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1096` to `1103`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch137 : ℕ :=
  computed_nat% (opRowBatchAt 1096 8)

/-- The stored value of the row `1096`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1096 : ℕ := slot (256 * 54) 0 opRowBatch137

/-- The row `1096` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1096_check : opRowCheckAt 1096 opRowSums1096 = true := by
  cega

/-- The stored value of the row `1097`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1097 : ℕ := slot (256 * 54) 1 opRowBatch137

/-- The row `1097` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1097_check : opRowCheckAt 1097 opRowSums1097 = true := by
  cega

/-- The stored value of the row `1098`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1098 : ℕ := slot (256 * 54) 2 opRowBatch137

/-- The row `1098` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1098_check : opRowCheckAt 1098 opRowSums1098 = true := by
  cega

/-- The stored value of the row `1099`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1099 : ℕ := slot (256 * 54) 3 opRowBatch137

/-- The row `1099` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1099_check : opRowCheckAt 1099 opRowSums1099 = true := by
  cega

/-- The stored value of the row `1100`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1100 : ℕ := slot (256 * 54) 4 opRowBatch137

/-- The row `1100` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1100_check : opRowCheckAt 1100 opRowSums1100 = true := by
  cega

/-- The stored value of the row `1101`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1101 : ℕ := slot (256 * 54) 5 opRowBatch137

/-- The row `1101` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1101_check : opRowCheckAt 1101 opRowSums1101 = true := by
  cega

/-- The stored value of the row `1102`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1102 : ℕ := slot (256 * 54) 6 opRowBatch137

/-- The row `1102` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1102_check : opRowCheckAt 1102 opRowSums1102 = true := by
  cega

/-- The stored value of the row `1103`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1103 : ℕ := slot (256 * 54) 7 opRowBatch137

/-- The row `1103` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1103_check : opRowCheckAt 1103 opRowSums1103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
