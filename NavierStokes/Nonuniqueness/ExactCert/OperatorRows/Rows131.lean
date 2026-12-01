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
# The rows `1048` to `1055` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1048` to `1055` add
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

* `opRowBatch131`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1048` to `opRowSums1055`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1048_check` to `opRowSums1055_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1048` to `1055`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch131 : ℕ :=
  computed_nat% (opRowBatchAt 1048 8)

/-- The stored value of the row `1048`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1048 : ℕ := slot (256 * 54) 0 opRowBatch131

/-- The row `1048` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1048_check : opRowCheckAt 1048 opRowSums1048 = true := by
  cega

/-- The stored value of the row `1049`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1049 : ℕ := slot (256 * 54) 1 opRowBatch131

/-- The row `1049` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1049_check : opRowCheckAt 1049 opRowSums1049 = true := by
  cega

/-- The stored value of the row `1050`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1050 : ℕ := slot (256 * 54) 2 opRowBatch131

/-- The row `1050` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1050_check : opRowCheckAt 1050 opRowSums1050 = true := by
  cega

/-- The stored value of the row `1051`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1051 : ℕ := slot (256 * 54) 3 opRowBatch131

/-- The row `1051` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1051_check : opRowCheckAt 1051 opRowSums1051 = true := by
  cega

/-- The stored value of the row `1052`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1052 : ℕ := slot (256 * 54) 4 opRowBatch131

/-- The row `1052` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1052_check : opRowCheckAt 1052 opRowSums1052 = true := by
  cega

/-- The stored value of the row `1053`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1053 : ℕ := slot (256 * 54) 5 opRowBatch131

/-- The row `1053` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1053_check : opRowCheckAt 1053 opRowSums1053 = true := by
  cega

/-- The stored value of the row `1054`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1054 : ℕ := slot (256 * 54) 6 opRowBatch131

/-- The row `1054` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1054_check : opRowCheckAt 1054 opRowSums1054 = true := by
  cega

/-- The stored value of the row `1055`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1055 : ℕ := slot (256 * 54) 7 opRowBatch131

/-- The row `1055` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1055_check : opRowCheckAt 1055 opRowSums1055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
