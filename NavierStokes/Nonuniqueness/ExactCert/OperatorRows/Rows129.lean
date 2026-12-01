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
# The rows `1032` to `1039` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1032` to `1039` add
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

* `opRowBatch129`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1032` to `opRowSums1039`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1032_check` to `opRowSums1039_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1032` to `1039`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch129 : ℕ :=
  computed_nat% (opRowBatchAt 1032 8)

/-- The stored value of the row `1032`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1032 : ℕ := slot (256 * 54) 0 opRowBatch129

/-- The row `1032` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1032_check : opRowCheckAt 1032 opRowSums1032 = true := by
  cega

/-- The stored value of the row `1033`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1033 : ℕ := slot (256 * 54) 1 opRowBatch129

/-- The row `1033` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1033_check : opRowCheckAt 1033 opRowSums1033 = true := by
  cega

/-- The stored value of the row `1034`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1034 : ℕ := slot (256 * 54) 2 opRowBatch129

/-- The row `1034` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1034_check : opRowCheckAt 1034 opRowSums1034 = true := by
  cega

/-- The stored value of the row `1035`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1035 : ℕ := slot (256 * 54) 3 opRowBatch129

/-- The row `1035` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1035_check : opRowCheckAt 1035 opRowSums1035 = true := by
  cega

/-- The stored value of the row `1036`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1036 : ℕ := slot (256 * 54) 4 opRowBatch129

/-- The row `1036` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1036_check : opRowCheckAt 1036 opRowSums1036 = true := by
  cega

/-- The stored value of the row `1037`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1037 : ℕ := slot (256 * 54) 5 opRowBatch129

/-- The row `1037` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1037_check : opRowCheckAt 1037 opRowSums1037 = true := by
  cega

/-- The stored value of the row `1038`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1038 : ℕ := slot (256 * 54) 6 opRowBatch129

/-- The row `1038` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1038_check : opRowCheckAt 1038 opRowSums1038 = true := by
  cega

/-- The stored value of the row `1039`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1039 : ℕ := slot (256 * 54) 7 opRowBatch129

/-- The row `1039` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1039_check : opRowCheckAt 1039 opRowSums1039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
