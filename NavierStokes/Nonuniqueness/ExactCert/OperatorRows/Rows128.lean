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
# The rows `1024` to `1031` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1024` to `1031` add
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

* `opRowBatch128`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1024` to `opRowSums1031`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1024_check` to `opRowSums1031_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1024` to `1031`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch128 : ℕ :=
  computed_nat% (opRowBatchAt 1024 8)

/-- The stored value of the row `1024`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1024 : ℕ := slot (256 * 54) 0 opRowBatch128

/-- The row `1024` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1024_check : opRowCheckAt 1024 opRowSums1024 = true := by
  cega

/-- The stored value of the row `1025`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1025 : ℕ := slot (256 * 54) 1 opRowBatch128

/-- The row `1025` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1025_check : opRowCheckAt 1025 opRowSums1025 = true := by
  cega

/-- The stored value of the row `1026`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1026 : ℕ := slot (256 * 54) 2 opRowBatch128

/-- The row `1026` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1026_check : opRowCheckAt 1026 opRowSums1026 = true := by
  cega

/-- The stored value of the row `1027`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1027 : ℕ := slot (256 * 54) 3 opRowBatch128

/-- The row `1027` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1027_check : opRowCheckAt 1027 opRowSums1027 = true := by
  cega

/-- The stored value of the row `1028`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1028 : ℕ := slot (256 * 54) 4 opRowBatch128

/-- The row `1028` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1028_check : opRowCheckAt 1028 opRowSums1028 = true := by
  cega

/-- The stored value of the row `1029`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1029 : ℕ := slot (256 * 54) 5 opRowBatch128

/-- The row `1029` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1029_check : opRowCheckAt 1029 opRowSums1029 = true := by
  cega

/-- The stored value of the row `1030`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1030 : ℕ := slot (256 * 54) 6 opRowBatch128

/-- The row `1030` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1030_check : opRowCheckAt 1030 opRowSums1030 = true := by
  cega

/-- The stored value of the row `1031`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1031 : ℕ := slot (256 * 54) 7 opRowBatch128

/-- The row `1031` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1031_check : opRowCheckAt 1031 opRowSums1031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
