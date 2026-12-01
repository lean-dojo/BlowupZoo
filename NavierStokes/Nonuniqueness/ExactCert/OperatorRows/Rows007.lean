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
# The rows `56` to `63` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `56` to `63` add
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

* `opRowBatch007`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0056` to `opRowSums0063`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0056_check` to `opRowSums0063_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `56` to `63`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch007 : ℕ :=
  computed_nat% (opRowBatchAt 56 8)

/-- The stored value of the row `56`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0056 : ℕ := slot (256 * 54) 0 opRowBatch007

/-- The row `56` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0056_check : opRowCheckAt 56 opRowSums0056 = true := by
  cega

/-- The stored value of the row `57`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0057 : ℕ := slot (256 * 54) 1 opRowBatch007

/-- The row `57` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0057_check : opRowCheckAt 57 opRowSums0057 = true := by
  cega

/-- The stored value of the row `58`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0058 : ℕ := slot (256 * 54) 2 opRowBatch007

/-- The row `58` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0058_check : opRowCheckAt 58 opRowSums0058 = true := by
  cega

/-- The stored value of the row `59`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0059 : ℕ := slot (256 * 54) 3 opRowBatch007

/-- The row `59` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0059_check : opRowCheckAt 59 opRowSums0059 = true := by
  cega

/-- The stored value of the row `60`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0060 : ℕ := slot (256 * 54) 4 opRowBatch007

/-- The row `60` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0060_check : opRowCheckAt 60 opRowSums0060 = true := by
  cega

/-- The stored value of the row `61`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0061 : ℕ := slot (256 * 54) 5 opRowBatch007

/-- The row `61` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0061_check : opRowCheckAt 61 opRowSums0061 = true := by
  cega

/-- The stored value of the row `62`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0062 : ℕ := slot (256 * 54) 6 opRowBatch007

/-- The row `62` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0062_check : opRowCheckAt 62 opRowSums0062 = true := by
  cega

/-- The stored value of the row `63`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0063 : ℕ := slot (256 * 54) 7 opRowBatch007

/-- The row `63` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0063_check : opRowCheckAt 63 opRowSums0063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
