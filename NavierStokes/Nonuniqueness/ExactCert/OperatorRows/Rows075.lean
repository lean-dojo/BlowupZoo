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
# The rows `600` to `607` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `600` to `607` add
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

* `opRowBatch075`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0600` to `opRowSums0607`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0600_check` to `opRowSums0607_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `600` to `607`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch075 : ℕ :=
  computed_nat% (opRowBatchAt 600 8)

/-- The stored value of the row `600`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0600 : ℕ := slot (256 * 54) 0 opRowBatch075

/-- The row `600` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0600_check : opRowCheckAt 600 opRowSums0600 = true := by
  cega

/-- The stored value of the row `601`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0601 : ℕ := slot (256 * 54) 1 opRowBatch075

/-- The row `601` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0601_check : opRowCheckAt 601 opRowSums0601 = true := by
  cega

/-- The stored value of the row `602`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0602 : ℕ := slot (256 * 54) 2 opRowBatch075

/-- The row `602` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0602_check : opRowCheckAt 602 opRowSums0602 = true := by
  cega

/-- The stored value of the row `603`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0603 : ℕ := slot (256 * 54) 3 opRowBatch075

/-- The row `603` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0603_check : opRowCheckAt 603 opRowSums0603 = true := by
  cega

/-- The stored value of the row `604`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0604 : ℕ := slot (256 * 54) 4 opRowBatch075

/-- The row `604` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0604_check : opRowCheckAt 604 opRowSums0604 = true := by
  cega

/-- The stored value of the row `605`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0605 : ℕ := slot (256 * 54) 5 opRowBatch075

/-- The row `605` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0605_check : opRowCheckAt 605 opRowSums0605 = true := by
  cega

/-- The stored value of the row `606`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0606 : ℕ := slot (256 * 54) 6 opRowBatch075

/-- The row `606` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0606_check : opRowCheckAt 606 opRowSums0606 = true := by
  cega

/-- The stored value of the row `607`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0607 : ℕ := slot (256 * 54) 7 opRowBatch075

/-- The row `607` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0607_check : opRowCheckAt 607 opRowSums0607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
