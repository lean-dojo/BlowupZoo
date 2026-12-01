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
# The rows `520` to `527` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `520` to `527` add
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

* `opRowBatch065`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0520` to `opRowSums0527`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0520_check` to `opRowSums0527_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `520` to `527`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch065 : ℕ :=
  computed_nat% (opRowBatchAt 520 8)

/-- The stored value of the row `520`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0520 : ℕ := slot (256 * 54) 0 opRowBatch065

/-- The row `520` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0520_check : opRowCheckAt 520 opRowSums0520 = true := by
  cega

/-- The stored value of the row `521`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0521 : ℕ := slot (256 * 54) 1 opRowBatch065

/-- The row `521` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0521_check : opRowCheckAt 521 opRowSums0521 = true := by
  cega

/-- The stored value of the row `522`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0522 : ℕ := slot (256 * 54) 2 opRowBatch065

/-- The row `522` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0522_check : opRowCheckAt 522 opRowSums0522 = true := by
  cega

/-- The stored value of the row `523`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0523 : ℕ := slot (256 * 54) 3 opRowBatch065

/-- The row `523` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0523_check : opRowCheckAt 523 opRowSums0523 = true := by
  cega

/-- The stored value of the row `524`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0524 : ℕ := slot (256 * 54) 4 opRowBatch065

/-- The row `524` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0524_check : opRowCheckAt 524 opRowSums0524 = true := by
  cega

/-- The stored value of the row `525`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0525 : ℕ := slot (256 * 54) 5 opRowBatch065

/-- The row `525` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0525_check : opRowCheckAt 525 opRowSums0525 = true := by
  cega

/-- The stored value of the row `526`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0526 : ℕ := slot (256 * 54) 6 opRowBatch065

/-- The row `526` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0526_check : opRowCheckAt 526 opRowSums0526 = true := by
  cega

/-- The stored value of the row `527`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0527 : ℕ := slot (256 * 54) 7 opRowBatch065

/-- The row `527` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0527_check : opRowCheckAt 527 opRowSums0527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
