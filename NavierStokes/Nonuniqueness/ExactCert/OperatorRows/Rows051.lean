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
# The rows `408` to `415` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `408` to `415` add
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

* `opRowBatch051`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0408` to `opRowSums0415`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0408_check` to `opRowSums0415_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `408` to `415`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch051 : ℕ :=
  computed_nat% (opRowBatchAt 408 8)

/-- The stored value of the row `408`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0408 : ℕ := slot (256 * 54) 0 opRowBatch051

/-- The row `408` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0408_check : opRowCheckAt 408 opRowSums0408 = true := by
  cega

/-- The stored value of the row `409`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0409 : ℕ := slot (256 * 54) 1 opRowBatch051

/-- The row `409` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0409_check : opRowCheckAt 409 opRowSums0409 = true := by
  cega

/-- The stored value of the row `410`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0410 : ℕ := slot (256 * 54) 2 opRowBatch051

/-- The row `410` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0410_check : opRowCheckAt 410 opRowSums0410 = true := by
  cega

/-- The stored value of the row `411`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0411 : ℕ := slot (256 * 54) 3 opRowBatch051

/-- The row `411` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0411_check : opRowCheckAt 411 opRowSums0411 = true := by
  cega

/-- The stored value of the row `412`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0412 : ℕ := slot (256 * 54) 4 opRowBatch051

/-- The row `412` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0412_check : opRowCheckAt 412 opRowSums0412 = true := by
  cega

/-- The stored value of the row `413`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0413 : ℕ := slot (256 * 54) 5 opRowBatch051

/-- The row `413` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0413_check : opRowCheckAt 413 opRowSums0413 = true := by
  cega

/-- The stored value of the row `414`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0414 : ℕ := slot (256 * 54) 6 opRowBatch051

/-- The row `414` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0414_check : opRowCheckAt 414 opRowSums0414 = true := by
  cega

/-- The stored value of the row `415`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0415 : ℕ := slot (256 * 54) 7 opRowBatch051

/-- The row `415` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0415_check : opRowCheckAt 415 opRowSums0415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
