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
# The rows `696` to `703` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `696` to `703` add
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

* `opRowBatch087`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0696` to `opRowSums0703`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0696_check` to `opRowSums0703_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `696` to `703`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch087 : ℕ :=
  computed_nat% (opRowBatchAt 696 8)

/-- The stored value of the row `696`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0696 : ℕ := slot (256 * 54) 0 opRowBatch087

/-- The row `696` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0696_check : opRowCheckAt 696 opRowSums0696 = true := by
  cega

/-- The stored value of the row `697`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0697 : ℕ := slot (256 * 54) 1 opRowBatch087

/-- The row `697` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0697_check : opRowCheckAt 697 opRowSums0697 = true := by
  cega

/-- The stored value of the row `698`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0698 : ℕ := slot (256 * 54) 2 opRowBatch087

/-- The row `698` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0698_check : opRowCheckAt 698 opRowSums0698 = true := by
  cega

/-- The stored value of the row `699`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0699 : ℕ := slot (256 * 54) 3 opRowBatch087

/-- The row `699` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0699_check : opRowCheckAt 699 opRowSums0699 = true := by
  cega

/-- The stored value of the row `700`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0700 : ℕ := slot (256 * 54) 4 opRowBatch087

/-- The row `700` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0700_check : opRowCheckAt 700 opRowSums0700 = true := by
  cega

/-- The stored value of the row `701`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0701 : ℕ := slot (256 * 54) 5 opRowBatch087

/-- The row `701` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0701_check : opRowCheckAt 701 opRowSums0701 = true := by
  cega

/-- The stored value of the row `702`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0702 : ℕ := slot (256 * 54) 6 opRowBatch087

/-- The row `702` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0702_check : opRowCheckAt 702 opRowSums0702 = true := by
  cega

/-- The stored value of the row `703`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0703 : ℕ := slot (256 * 54) 7 opRowBatch087

/-- The row `703` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0703_check : opRowCheckAt 703 opRowSums0703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
