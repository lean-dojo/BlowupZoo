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
# The rows `968` to `975` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `968` to `975` add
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

* `opRowBatch121`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0968` to `opRowSums0975`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0968_check` to `opRowSums0975_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `968` to `975`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch121 : ℕ :=
  computed_nat% (opRowBatchAt 968 8)

/-- The stored value of the row `968`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0968 : ℕ := slot (256 * 54) 0 opRowBatch121

/-- The row `968` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0968_check : opRowCheckAt 968 opRowSums0968 = true := by
  cega

/-- The stored value of the row `969`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0969 : ℕ := slot (256 * 54) 1 opRowBatch121

/-- The row `969` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0969_check : opRowCheckAt 969 opRowSums0969 = true := by
  cega

/-- The stored value of the row `970`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0970 : ℕ := slot (256 * 54) 2 opRowBatch121

/-- The row `970` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0970_check : opRowCheckAt 970 opRowSums0970 = true := by
  cega

/-- The stored value of the row `971`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0971 : ℕ := slot (256 * 54) 3 opRowBatch121

/-- The row `971` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0971_check : opRowCheckAt 971 opRowSums0971 = true := by
  cega

/-- The stored value of the row `972`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0972 : ℕ := slot (256 * 54) 4 opRowBatch121

/-- The row `972` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0972_check : opRowCheckAt 972 opRowSums0972 = true := by
  cega

/-- The stored value of the row `973`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0973 : ℕ := slot (256 * 54) 5 opRowBatch121

/-- The row `973` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0973_check : opRowCheckAt 973 opRowSums0973 = true := by
  cega

/-- The stored value of the row `974`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0974 : ℕ := slot (256 * 54) 6 opRowBatch121

/-- The row `974` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0974_check : opRowCheckAt 974 opRowSums0974 = true := by
  cega

/-- The stored value of the row `975`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0975 : ℕ := slot (256 * 54) 7 opRowBatch121

/-- The row `975` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0975_check : opRowCheckAt 975 opRowSums0975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
