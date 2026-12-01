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
# The rows `1352` to `1359` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1352` to `1359` add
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

* `opRowBatch169`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1352` to `opRowSums1359`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1352_check` to `opRowSums1359_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1352` to `1359`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch169 : ℕ :=
  computed_nat% (opRowBatchAt 1352 8)

/-- The stored value of the row `1352`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1352 : ℕ := slot (256 * 54) 0 opRowBatch169

/-- The row `1352` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1352_check : opRowCheckAt 1352 opRowSums1352 = true := by
  cega

/-- The stored value of the row `1353`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1353 : ℕ := slot (256 * 54) 1 opRowBatch169

/-- The row `1353` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1353_check : opRowCheckAt 1353 opRowSums1353 = true := by
  cega

/-- The stored value of the row `1354`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1354 : ℕ := slot (256 * 54) 2 opRowBatch169

/-- The row `1354` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1354_check : opRowCheckAt 1354 opRowSums1354 = true := by
  cega

/-- The stored value of the row `1355`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1355 : ℕ := slot (256 * 54) 3 opRowBatch169

/-- The row `1355` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1355_check : opRowCheckAt 1355 opRowSums1355 = true := by
  cega

/-- The stored value of the row `1356`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1356 : ℕ := slot (256 * 54) 4 opRowBatch169

/-- The row `1356` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1356_check : opRowCheckAt 1356 opRowSums1356 = true := by
  cega

/-- The stored value of the row `1357`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1357 : ℕ := slot (256 * 54) 5 opRowBatch169

/-- The row `1357` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1357_check : opRowCheckAt 1357 opRowSums1357 = true := by
  cega

/-- The stored value of the row `1358`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1358 : ℕ := slot (256 * 54) 6 opRowBatch169

/-- The row `1358` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1358_check : opRowCheckAt 1358 opRowSums1358 = true := by
  cega

/-- The stored value of the row `1359`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1359 : ℕ := slot (256 * 54) 7 opRowBatch169

/-- The row `1359` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1359_check : opRowCheckAt 1359 opRowSums1359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
