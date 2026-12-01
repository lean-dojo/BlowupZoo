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
# The rows `1312` to `1319` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1312` to `1319` add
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

* `opRowBatch164`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1312` to `opRowSums1319`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1312_check` to `opRowSums1319_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1312` to `1319`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch164 : ℕ :=
  computed_nat% (opRowBatchAt 1312 8)

/-- The stored value of the row `1312`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1312 : ℕ := slot (256 * 54) 0 opRowBatch164

/-- The row `1312` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1312_check : opRowCheckAt 1312 opRowSums1312 = true := by
  cega

/-- The stored value of the row `1313`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1313 : ℕ := slot (256 * 54) 1 opRowBatch164

/-- The row `1313` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1313_check : opRowCheckAt 1313 opRowSums1313 = true := by
  cega

/-- The stored value of the row `1314`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1314 : ℕ := slot (256 * 54) 2 opRowBatch164

/-- The row `1314` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1314_check : opRowCheckAt 1314 opRowSums1314 = true := by
  cega

/-- The stored value of the row `1315`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1315 : ℕ := slot (256 * 54) 3 opRowBatch164

/-- The row `1315` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1315_check : opRowCheckAt 1315 opRowSums1315 = true := by
  cega

/-- The stored value of the row `1316`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1316 : ℕ := slot (256 * 54) 4 opRowBatch164

/-- The row `1316` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1316_check : opRowCheckAt 1316 opRowSums1316 = true := by
  cega

/-- The stored value of the row `1317`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1317 : ℕ := slot (256 * 54) 5 opRowBatch164

/-- The row `1317` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1317_check : opRowCheckAt 1317 opRowSums1317 = true := by
  cega

/-- The stored value of the row `1318`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1318 : ℕ := slot (256 * 54) 6 opRowBatch164

/-- The row `1318` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1318_check : opRowCheckAt 1318 opRowSums1318 = true := by
  cega

/-- The stored value of the row `1319`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1319 : ℕ := slot (256 * 54) 7 opRowBatch164

/-- The row `1319` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1319_check : opRowCheckAt 1319 opRowSums1319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
