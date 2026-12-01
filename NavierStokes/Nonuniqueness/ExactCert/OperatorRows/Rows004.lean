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
# The rows `32` to `39` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `32` to `39` add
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

* `opRowBatch004`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0032` to `opRowSums0039`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0032_check` to `opRowSums0039_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `32` to `39`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch004 : ℕ :=
  computed_nat% (opRowBatchAt 32 8)

/-- The stored value of the row `32`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0032 : ℕ := slot (256 * 54) 0 opRowBatch004

/-- The row `32` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0032_check : opRowCheckAt 32 opRowSums0032 = true := by
  cega

/-- The stored value of the row `33`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0033 : ℕ := slot (256 * 54) 1 opRowBatch004

/-- The row `33` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0033_check : opRowCheckAt 33 opRowSums0033 = true := by
  cega

/-- The stored value of the row `34`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0034 : ℕ := slot (256 * 54) 2 opRowBatch004

/-- The row `34` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0034_check : opRowCheckAt 34 opRowSums0034 = true := by
  cega

/-- The stored value of the row `35`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0035 : ℕ := slot (256 * 54) 3 opRowBatch004

/-- The row `35` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0035_check : opRowCheckAt 35 opRowSums0035 = true := by
  cega

/-- The stored value of the row `36`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0036 : ℕ := slot (256 * 54) 4 opRowBatch004

/-- The row `36` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0036_check : opRowCheckAt 36 opRowSums0036 = true := by
  cega

/-- The stored value of the row `37`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0037 : ℕ := slot (256 * 54) 5 opRowBatch004

/-- The row `37` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0037_check : opRowCheckAt 37 opRowSums0037 = true := by
  cega

/-- The stored value of the row `38`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0038 : ℕ := slot (256 * 54) 6 opRowBatch004

/-- The row `38` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0038_check : opRowCheckAt 38 opRowSums0038 = true := by
  cega

/-- The stored value of the row `39`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0039 : ℕ := slot (256 * 54) 7 opRowBatch004

/-- The row `39` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0039_check : opRowCheckAt 39 opRowSums0039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
