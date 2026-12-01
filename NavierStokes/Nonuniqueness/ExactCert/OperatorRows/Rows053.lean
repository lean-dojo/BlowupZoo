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
# The rows `424` to `431` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `424` to `431` add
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

* `opRowBatch053`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0424` to `opRowSums0431`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0424_check` to `opRowSums0431_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `424` to `431`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch053 : ℕ :=
  computed_nat% (opRowBatchAt 424 8)

/-- The stored value of the row `424`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0424 : ℕ := slot (256 * 54) 0 opRowBatch053

/-- The row `424` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0424_check : opRowCheckAt 424 opRowSums0424 = true := by
  cega

/-- The stored value of the row `425`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0425 : ℕ := slot (256 * 54) 1 opRowBatch053

/-- The row `425` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0425_check : opRowCheckAt 425 opRowSums0425 = true := by
  cega

/-- The stored value of the row `426`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0426 : ℕ := slot (256 * 54) 2 opRowBatch053

/-- The row `426` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0426_check : opRowCheckAt 426 opRowSums0426 = true := by
  cega

/-- The stored value of the row `427`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0427 : ℕ := slot (256 * 54) 3 opRowBatch053

/-- The row `427` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0427_check : opRowCheckAt 427 opRowSums0427 = true := by
  cega

/-- The stored value of the row `428`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0428 : ℕ := slot (256 * 54) 4 opRowBatch053

/-- The row `428` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0428_check : opRowCheckAt 428 opRowSums0428 = true := by
  cega

/-- The stored value of the row `429`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0429 : ℕ := slot (256 * 54) 5 opRowBatch053

/-- The row `429` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0429_check : opRowCheckAt 429 opRowSums0429 = true := by
  cega

/-- The stored value of the row `430`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0430 : ℕ := slot (256 * 54) 6 opRowBatch053

/-- The row `430` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0430_check : opRowCheckAt 430 opRowSums0430 = true := by
  cega

/-- The stored value of the row `431`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0431 : ℕ := slot (256 * 54) 7 opRowBatch053

/-- The row `431` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0431_check : opRowCheckAt 431 opRowSums0431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
