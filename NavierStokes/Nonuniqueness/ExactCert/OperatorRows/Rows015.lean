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
# The rows `120` to `127` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `120` to `127` add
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

* `opRowBatch015`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0120` to `opRowSums0127`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0120_check` to `opRowSums0127_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `120` to `127`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch015 : ℕ :=
  computed_nat% (opRowBatchAt 120 8)

/-- The stored value of the row `120`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0120 : ℕ := slot (256 * 54) 0 opRowBatch015

/-- The row `120` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0120_check : opRowCheckAt 120 opRowSums0120 = true := by
  cega

/-- The stored value of the row `121`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0121 : ℕ := slot (256 * 54) 1 opRowBatch015

/-- The row `121` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0121_check : opRowCheckAt 121 opRowSums0121 = true := by
  cega

/-- The stored value of the row `122`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0122 : ℕ := slot (256 * 54) 2 opRowBatch015

/-- The row `122` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0122_check : opRowCheckAt 122 opRowSums0122 = true := by
  cega

/-- The stored value of the row `123`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0123 : ℕ := slot (256 * 54) 3 opRowBatch015

/-- The row `123` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0123_check : opRowCheckAt 123 opRowSums0123 = true := by
  cega

/-- The stored value of the row `124`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0124 : ℕ := slot (256 * 54) 4 opRowBatch015

/-- The row `124` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0124_check : opRowCheckAt 124 opRowSums0124 = true := by
  cega

/-- The stored value of the row `125`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0125 : ℕ := slot (256 * 54) 5 opRowBatch015

/-- The row `125` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0125_check : opRowCheckAt 125 opRowSums0125 = true := by
  cega

/-- The stored value of the row `126`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0126 : ℕ := slot (256 * 54) 6 opRowBatch015

/-- The row `126` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0126_check : opRowCheckAt 126 opRowSums0126 = true := by
  cega

/-- The stored value of the row `127`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0127 : ℕ := slot (256 * 54) 7 opRowBatch015

/-- The row `127` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0127_check : opRowCheckAt 127 opRowSums0127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
