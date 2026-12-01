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
# The rows `1208` to `1215` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1208` to `1215` add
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

* `opRowBatch151`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1208` to `opRowSums1215`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1208_check` to `opRowSums1215_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1208` to `1215`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch151 : ℕ :=
  computed_nat% (opRowBatchAt 1208 8)

/-- The stored value of the row `1208`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1208 : ℕ := slot (256 * 54) 0 opRowBatch151

/-- The row `1208` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1208_check : opRowCheckAt 1208 opRowSums1208 = true := by
  cega

/-- The stored value of the row `1209`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1209 : ℕ := slot (256 * 54) 1 opRowBatch151

/-- The row `1209` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1209_check : opRowCheckAt 1209 opRowSums1209 = true := by
  cega

/-- The stored value of the row `1210`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1210 : ℕ := slot (256 * 54) 2 opRowBatch151

/-- The row `1210` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1210_check : opRowCheckAt 1210 opRowSums1210 = true := by
  cega

/-- The stored value of the row `1211`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1211 : ℕ := slot (256 * 54) 3 opRowBatch151

/-- The row `1211` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1211_check : opRowCheckAt 1211 opRowSums1211 = true := by
  cega

/-- The stored value of the row `1212`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1212 : ℕ := slot (256 * 54) 4 opRowBatch151

/-- The row `1212` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1212_check : opRowCheckAt 1212 opRowSums1212 = true := by
  cega

/-- The stored value of the row `1213`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1213 : ℕ := slot (256 * 54) 5 opRowBatch151

/-- The row `1213` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1213_check : opRowCheckAt 1213 opRowSums1213 = true := by
  cega

/-- The stored value of the row `1214`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1214 : ℕ := slot (256 * 54) 6 opRowBatch151

/-- The row `1214` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1214_check : opRowCheckAt 1214 opRowSums1214 = true := by
  cega

/-- The stored value of the row `1215`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1215 : ℕ := slot (256 * 54) 7 opRowBatch151

/-- The row `1215` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1215_check : opRowCheckAt 1215 opRowSums1215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
