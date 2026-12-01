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
# The rows `400` to `407` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `400` to `407` add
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

* `opRowBatch050`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0400` to `opRowSums0407`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0400_check` to `opRowSums0407_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `400` to `407`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch050 : ℕ :=
  computed_nat% (opRowBatchAt 400 8)

/-- The stored value of the row `400`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0400 : ℕ := slot (256 * 54) 0 opRowBatch050

/-- The row `400` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0400_check : opRowCheckAt 400 opRowSums0400 = true := by
  cega

/-- The stored value of the row `401`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0401 : ℕ := slot (256 * 54) 1 opRowBatch050

/-- The row `401` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0401_check : opRowCheckAt 401 opRowSums0401 = true := by
  cega

/-- The stored value of the row `402`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0402 : ℕ := slot (256 * 54) 2 opRowBatch050

/-- The row `402` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0402_check : opRowCheckAt 402 opRowSums0402 = true := by
  cega

/-- The stored value of the row `403`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0403 : ℕ := slot (256 * 54) 3 opRowBatch050

/-- The row `403` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0403_check : opRowCheckAt 403 opRowSums0403 = true := by
  cega

/-- The stored value of the row `404`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0404 : ℕ := slot (256 * 54) 4 opRowBatch050

/-- The row `404` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0404_check : opRowCheckAt 404 opRowSums0404 = true := by
  cega

/-- The stored value of the row `405`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0405 : ℕ := slot (256 * 54) 5 opRowBatch050

/-- The row `405` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0405_check : opRowCheckAt 405 opRowSums0405 = true := by
  cega

/-- The stored value of the row `406`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0406 : ℕ := slot (256 * 54) 6 opRowBatch050

/-- The row `406` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0406_check : opRowCheckAt 406 opRowSums0406 = true := by
  cega

/-- The stored value of the row `407`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0407 : ℕ := slot (256 * 54) 7 opRowBatch050

/-- The row `407` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0407_check : opRowCheckAt 407 opRowSums0407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
