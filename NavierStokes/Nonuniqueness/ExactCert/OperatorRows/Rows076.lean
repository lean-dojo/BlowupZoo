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
# The rows `608` to `615` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `608` to `615` add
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

* `opRowBatch076`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0608` to `opRowSums0615`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0608_check` to `opRowSums0615_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `608` to `615`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch076 : ℕ :=
  computed_nat% (opRowBatchAt 608 8)

/-- The stored value of the row `608`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0608 : ℕ := slot (256 * 54) 0 opRowBatch076

/-- The row `608` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0608_check : opRowCheckAt 608 opRowSums0608 = true := by
  cega

/-- The stored value of the row `609`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0609 : ℕ := slot (256 * 54) 1 opRowBatch076

/-- The row `609` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0609_check : opRowCheckAt 609 opRowSums0609 = true := by
  cega

/-- The stored value of the row `610`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0610 : ℕ := slot (256 * 54) 2 opRowBatch076

/-- The row `610` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0610_check : opRowCheckAt 610 opRowSums0610 = true := by
  cega

/-- The stored value of the row `611`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0611 : ℕ := slot (256 * 54) 3 opRowBatch076

/-- The row `611` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0611_check : opRowCheckAt 611 opRowSums0611 = true := by
  cega

/-- The stored value of the row `612`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0612 : ℕ := slot (256 * 54) 4 opRowBatch076

/-- The row `612` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0612_check : opRowCheckAt 612 opRowSums0612 = true := by
  cega

/-- The stored value of the row `613`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0613 : ℕ := slot (256 * 54) 5 opRowBatch076

/-- The row `613` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0613_check : opRowCheckAt 613 opRowSums0613 = true := by
  cega

/-- The stored value of the row `614`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0614 : ℕ := slot (256 * 54) 6 opRowBatch076

/-- The row `614` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0614_check : opRowCheckAt 614 opRowSums0614 = true := by
  cega

/-- The stored value of the row `615`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0615 : ℕ := slot (256 * 54) 7 opRowBatch076

/-- The row `615` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0615_check : opRowCheckAt 615 opRowSums0615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
