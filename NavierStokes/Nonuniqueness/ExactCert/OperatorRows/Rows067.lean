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
# The rows `536` to `543` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `536` to `543` add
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

* `opRowBatch067`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0536` to `opRowSums0543`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0536_check` to `opRowSums0543_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `536` to `543`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch067 : ℕ :=
  computed_nat% (opRowBatchAt 536 8)

/-- The stored value of the row `536`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0536 : ℕ := slot (256 * 54) 0 opRowBatch067

/-- The row `536` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0536_check : opRowCheckAt 536 opRowSums0536 = true := by
  cega

/-- The stored value of the row `537`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0537 : ℕ := slot (256 * 54) 1 opRowBatch067

/-- The row `537` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0537_check : opRowCheckAt 537 opRowSums0537 = true := by
  cega

/-- The stored value of the row `538`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0538 : ℕ := slot (256 * 54) 2 opRowBatch067

/-- The row `538` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0538_check : opRowCheckAt 538 opRowSums0538 = true := by
  cega

/-- The stored value of the row `539`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0539 : ℕ := slot (256 * 54) 3 opRowBatch067

/-- The row `539` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0539_check : opRowCheckAt 539 opRowSums0539 = true := by
  cega

/-- The stored value of the row `540`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0540 : ℕ := slot (256 * 54) 4 opRowBatch067

/-- The row `540` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0540_check : opRowCheckAt 540 opRowSums0540 = true := by
  cega

/-- The stored value of the row `541`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0541 : ℕ := slot (256 * 54) 5 opRowBatch067

/-- The row `541` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0541_check : opRowCheckAt 541 opRowSums0541 = true := by
  cega

/-- The stored value of the row `542`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0542 : ℕ := slot (256 * 54) 6 opRowBatch067

/-- The row `542` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0542_check : opRowCheckAt 542 opRowSums0542 = true := by
  cega

/-- The stored value of the row `543`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0543 : ℕ := slot (256 * 54) 7 opRowBatch067

/-- The row `543` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0543_check : opRowCheckAt 543 opRowSums0543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
