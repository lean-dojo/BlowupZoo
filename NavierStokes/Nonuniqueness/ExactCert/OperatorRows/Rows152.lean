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
# The rows `1216` to `1223` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1216` to `1223` add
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

* `opRowBatch152`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1216` to `opRowSums1223`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1216_check` to `opRowSums1223_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1216` to `1223`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch152 : ℕ :=
  computed_nat% (opRowBatchAt 1216 8)

/-- The stored value of the row `1216`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1216 : ℕ := slot (256 * 54) 0 opRowBatch152

/-- The row `1216` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1216_check : opRowCheckAt 1216 opRowSums1216 = true := by
  cega

/-- The stored value of the row `1217`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1217 : ℕ := slot (256 * 54) 1 opRowBatch152

/-- The row `1217` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1217_check : opRowCheckAt 1217 opRowSums1217 = true := by
  cega

/-- The stored value of the row `1218`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1218 : ℕ := slot (256 * 54) 2 opRowBatch152

/-- The row `1218` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1218_check : opRowCheckAt 1218 opRowSums1218 = true := by
  cega

/-- The stored value of the row `1219`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1219 : ℕ := slot (256 * 54) 3 opRowBatch152

/-- The row `1219` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1219_check : opRowCheckAt 1219 opRowSums1219 = true := by
  cega

/-- The stored value of the row `1220`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1220 : ℕ := slot (256 * 54) 4 opRowBatch152

/-- The row `1220` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1220_check : opRowCheckAt 1220 opRowSums1220 = true := by
  cega

/-- The stored value of the row `1221`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1221 : ℕ := slot (256 * 54) 5 opRowBatch152

/-- The row `1221` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1221_check : opRowCheckAt 1221 opRowSums1221 = true := by
  cega

/-- The stored value of the row `1222`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1222 : ℕ := slot (256 * 54) 6 opRowBatch152

/-- The row `1222` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1222_check : opRowCheckAt 1222 opRowSums1222 = true := by
  cega

/-- The stored value of the row `1223`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1223 : ℕ := slot (256 * 54) 7 opRowBatch152

/-- The row `1223` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1223_check : opRowCheckAt 1223 opRowSums1223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
