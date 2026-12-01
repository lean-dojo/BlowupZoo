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
# The rows `992` to `999` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `992` to `999` add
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

* `opRowBatch124`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0992` to `opRowSums0999`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0992_check` to `opRowSums0999_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `992` to `999`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch124 : ℕ :=
  computed_nat% (opRowBatchAt 992 8)

/-- The stored value of the row `992`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0992 : ℕ := slot (256 * 54) 0 opRowBatch124

/-- The row `992` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0992_check : opRowCheckAt 992 opRowSums0992 = true := by
  cega

/-- The stored value of the row `993`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0993 : ℕ := slot (256 * 54) 1 opRowBatch124

/-- The row `993` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0993_check : opRowCheckAt 993 opRowSums0993 = true := by
  cega

/-- The stored value of the row `994`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0994 : ℕ := slot (256 * 54) 2 opRowBatch124

/-- The row `994` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0994_check : opRowCheckAt 994 opRowSums0994 = true := by
  cega

/-- The stored value of the row `995`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0995 : ℕ := slot (256 * 54) 3 opRowBatch124

/-- The row `995` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0995_check : opRowCheckAt 995 opRowSums0995 = true := by
  cega

/-- The stored value of the row `996`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0996 : ℕ := slot (256 * 54) 4 opRowBatch124

/-- The row `996` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0996_check : opRowCheckAt 996 opRowSums0996 = true := by
  cega

/-- The stored value of the row `997`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0997 : ℕ := slot (256 * 54) 5 opRowBatch124

/-- The row `997` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0997_check : opRowCheckAt 997 opRowSums0997 = true := by
  cega

/-- The stored value of the row `998`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0998 : ℕ := slot (256 * 54) 6 opRowBatch124

/-- The row `998` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0998_check : opRowCheckAt 998 opRowSums0998 = true := by
  cega

/-- The stored value of the row `999`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0999 : ℕ := slot (256 * 54) 7 opRowBatch124

/-- The row `999` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0999_check : opRowCheckAt 999 opRowSums0999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
