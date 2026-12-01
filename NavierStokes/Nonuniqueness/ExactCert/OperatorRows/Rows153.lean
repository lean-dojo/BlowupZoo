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
# The rows `1224` to `1231` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1224` to `1231` add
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

* `opRowBatch153`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1224` to `opRowSums1231`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1224_check` to `opRowSums1231_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1224` to `1231`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch153 : ℕ :=
  computed_nat% (opRowBatchAt 1224 8)

/-- The stored value of the row `1224`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1224 : ℕ := slot (256 * 54) 0 opRowBatch153

/-- The row `1224` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1224_check : opRowCheckAt 1224 opRowSums1224 = true := by
  cega

/-- The stored value of the row `1225`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1225 : ℕ := slot (256 * 54) 1 opRowBatch153

/-- The row `1225` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1225_check : opRowCheckAt 1225 opRowSums1225 = true := by
  cega

/-- The stored value of the row `1226`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1226 : ℕ := slot (256 * 54) 2 opRowBatch153

/-- The row `1226` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1226_check : opRowCheckAt 1226 opRowSums1226 = true := by
  cega

/-- The stored value of the row `1227`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1227 : ℕ := slot (256 * 54) 3 opRowBatch153

/-- The row `1227` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1227_check : opRowCheckAt 1227 opRowSums1227 = true := by
  cega

/-- The stored value of the row `1228`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1228 : ℕ := slot (256 * 54) 4 opRowBatch153

/-- The row `1228` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1228_check : opRowCheckAt 1228 opRowSums1228 = true := by
  cega

/-- The stored value of the row `1229`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1229 : ℕ := slot (256 * 54) 5 opRowBatch153

/-- The row `1229` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1229_check : opRowCheckAt 1229 opRowSums1229 = true := by
  cega

/-- The stored value of the row `1230`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1230 : ℕ := slot (256 * 54) 6 opRowBatch153

/-- The row `1230` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1230_check : opRowCheckAt 1230 opRowSums1230 = true := by
  cega

/-- The stored value of the row `1231`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1231 : ℕ := slot (256 * 54) 7 opRowBatch153

/-- The row `1231` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1231_check : opRowCheckAt 1231 opRowSums1231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
