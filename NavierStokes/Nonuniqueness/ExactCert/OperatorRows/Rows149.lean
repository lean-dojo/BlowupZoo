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
# The rows `1192` to `1199` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1192` to `1199` add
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

* `opRowBatch149`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1192` to `opRowSums1199`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1192_check` to `opRowSums1199_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1192` to `1199`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch149 : ℕ :=
  computed_nat% (opRowBatchAt 1192 8)

/-- The stored value of the row `1192`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1192 : ℕ := slot (256 * 54) 0 opRowBatch149

/-- The row `1192` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1192_check : opRowCheckAt 1192 opRowSums1192 = true := by
  cega

/-- The stored value of the row `1193`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1193 : ℕ := slot (256 * 54) 1 opRowBatch149

/-- The row `1193` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1193_check : opRowCheckAt 1193 opRowSums1193 = true := by
  cega

/-- The stored value of the row `1194`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1194 : ℕ := slot (256 * 54) 2 opRowBatch149

/-- The row `1194` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1194_check : opRowCheckAt 1194 opRowSums1194 = true := by
  cega

/-- The stored value of the row `1195`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1195 : ℕ := slot (256 * 54) 3 opRowBatch149

/-- The row `1195` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1195_check : opRowCheckAt 1195 opRowSums1195 = true := by
  cega

/-- The stored value of the row `1196`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1196 : ℕ := slot (256 * 54) 4 opRowBatch149

/-- The row `1196` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1196_check : opRowCheckAt 1196 opRowSums1196 = true := by
  cega

/-- The stored value of the row `1197`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1197 : ℕ := slot (256 * 54) 5 opRowBatch149

/-- The row `1197` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1197_check : opRowCheckAt 1197 opRowSums1197 = true := by
  cega

/-- The stored value of the row `1198`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1198 : ℕ := slot (256 * 54) 6 opRowBatch149

/-- The row `1198` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1198_check : opRowCheckAt 1198 opRowSums1198 = true := by
  cega

/-- The stored value of the row `1199`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1199 : ℕ := slot (256 * 54) 7 opRowBatch149

/-- The row `1199` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1199_check : opRowCheckAt 1199 opRowSums1199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
