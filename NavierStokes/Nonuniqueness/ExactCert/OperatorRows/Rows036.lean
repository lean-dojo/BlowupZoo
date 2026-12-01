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
# The rows `288` to `295` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `288` to `295` add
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

* `opRowBatch036`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0288` to `opRowSums0295`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0288_check` to `opRowSums0295_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `288` to `295`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch036 : ℕ :=
  computed_nat% (opRowBatchAt 288 8)

/-- The stored value of the row `288`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0288 : ℕ := slot (256 * 54) 0 opRowBatch036

/-- The row `288` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0288_check : opRowCheckAt 288 opRowSums0288 = true := by
  cega

/-- The stored value of the row `289`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0289 : ℕ := slot (256 * 54) 1 opRowBatch036

/-- The row `289` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0289_check : opRowCheckAt 289 opRowSums0289 = true := by
  cega

/-- The stored value of the row `290`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0290 : ℕ := slot (256 * 54) 2 opRowBatch036

/-- The row `290` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0290_check : opRowCheckAt 290 opRowSums0290 = true := by
  cega

/-- The stored value of the row `291`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0291 : ℕ := slot (256 * 54) 3 opRowBatch036

/-- The row `291` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0291_check : opRowCheckAt 291 opRowSums0291 = true := by
  cega

/-- The stored value of the row `292`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0292 : ℕ := slot (256 * 54) 4 opRowBatch036

/-- The row `292` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0292_check : opRowCheckAt 292 opRowSums0292 = true := by
  cega

/-- The stored value of the row `293`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0293 : ℕ := slot (256 * 54) 5 opRowBatch036

/-- The row `293` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0293_check : opRowCheckAt 293 opRowSums0293 = true := by
  cega

/-- The stored value of the row `294`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0294 : ℕ := slot (256 * 54) 6 opRowBatch036

/-- The row `294` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0294_check : opRowCheckAt 294 opRowSums0294 = true := by
  cega

/-- The stored value of the row `295`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0295 : ℕ := slot (256 * 54) 7 opRowBatch036

/-- The row `295` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0295_check : opRowCheckAt 295 opRowSums0295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
