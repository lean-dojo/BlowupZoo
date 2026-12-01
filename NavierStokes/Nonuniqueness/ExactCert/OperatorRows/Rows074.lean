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
# The rows `592` to `599` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `592` to `599` add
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

* `opRowBatch074`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0592` to `opRowSums0599`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0592_check` to `opRowSums0599_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `592` to `599`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch074 : ℕ :=
  computed_nat% (opRowBatchAt 592 8)

/-- The stored value of the row `592`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0592 : ℕ := slot (256 * 54) 0 opRowBatch074

/-- The row `592` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0592_check : opRowCheckAt 592 opRowSums0592 = true := by
  cega

/-- The stored value of the row `593`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0593 : ℕ := slot (256 * 54) 1 opRowBatch074

/-- The row `593` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0593_check : opRowCheckAt 593 opRowSums0593 = true := by
  cega

/-- The stored value of the row `594`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0594 : ℕ := slot (256 * 54) 2 opRowBatch074

/-- The row `594` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0594_check : opRowCheckAt 594 opRowSums0594 = true := by
  cega

/-- The stored value of the row `595`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0595 : ℕ := slot (256 * 54) 3 opRowBatch074

/-- The row `595` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0595_check : opRowCheckAt 595 opRowSums0595 = true := by
  cega

/-- The stored value of the row `596`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0596 : ℕ := slot (256 * 54) 4 opRowBatch074

/-- The row `596` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0596_check : opRowCheckAt 596 opRowSums0596 = true := by
  cega

/-- The stored value of the row `597`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0597 : ℕ := slot (256 * 54) 5 opRowBatch074

/-- The row `597` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0597_check : opRowCheckAt 597 opRowSums0597 = true := by
  cega

/-- The stored value of the row `598`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0598 : ℕ := slot (256 * 54) 6 opRowBatch074

/-- The row `598` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0598_check : opRowCheckAt 598 opRowSums0598 = true := by
  cega

/-- The stored value of the row `599`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0599 : ℕ := slot (256 * 54) 7 opRowBatch074

/-- The row `599` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0599_check : opRowCheckAt 599 opRowSums0599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
