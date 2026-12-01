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
# The rows `552` to `559` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `552` to `559` add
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

* `opRowBatch069`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0552` to `opRowSums0559`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0552_check` to `opRowSums0559_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `552` to `559`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch069 : ℕ :=
  computed_nat% (opRowBatchAt 552 8)

/-- The stored value of the row `552`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0552 : ℕ := slot (256 * 54) 0 opRowBatch069

/-- The row `552` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0552_check : opRowCheckAt 552 opRowSums0552 = true := by
  cega

/-- The stored value of the row `553`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0553 : ℕ := slot (256 * 54) 1 opRowBatch069

/-- The row `553` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0553_check : opRowCheckAt 553 opRowSums0553 = true := by
  cega

/-- The stored value of the row `554`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0554 : ℕ := slot (256 * 54) 2 opRowBatch069

/-- The row `554` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0554_check : opRowCheckAt 554 opRowSums0554 = true := by
  cega

/-- The stored value of the row `555`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0555 : ℕ := slot (256 * 54) 3 opRowBatch069

/-- The row `555` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0555_check : opRowCheckAt 555 opRowSums0555 = true := by
  cega

/-- The stored value of the row `556`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0556 : ℕ := slot (256 * 54) 4 opRowBatch069

/-- The row `556` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0556_check : opRowCheckAt 556 opRowSums0556 = true := by
  cega

/-- The stored value of the row `557`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0557 : ℕ := slot (256 * 54) 5 opRowBatch069

/-- The row `557` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0557_check : opRowCheckAt 557 opRowSums0557 = true := by
  cega

/-- The stored value of the row `558`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0558 : ℕ := slot (256 * 54) 6 opRowBatch069

/-- The row `558` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0558_check : opRowCheckAt 558 opRowSums0558 = true := by
  cega

/-- The stored value of the row `559`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0559 : ℕ := slot (256 * 54) 7 opRowBatch069

/-- The row `559` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0559_check : opRowCheckAt 559 opRowSums0559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
