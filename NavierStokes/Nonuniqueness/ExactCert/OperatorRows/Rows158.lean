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
# The rows `1264` to `1271` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1264` to `1271` add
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

* `opRowBatch158`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1264` to `opRowSums1271`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1264_check` to `opRowSums1271_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1264` to `1271`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch158 : ℕ :=
  computed_nat% (opRowBatchAt 1264 8)

/-- The stored value of the row `1264`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1264 : ℕ := slot (256 * 54) 0 opRowBatch158

/-- The row `1264` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1264_check : opRowCheckAt 1264 opRowSums1264 = true := by
  cega

/-- The stored value of the row `1265`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1265 : ℕ := slot (256 * 54) 1 opRowBatch158

/-- The row `1265` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1265_check : opRowCheckAt 1265 opRowSums1265 = true := by
  cega

/-- The stored value of the row `1266`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1266 : ℕ := slot (256 * 54) 2 opRowBatch158

/-- The row `1266` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1266_check : opRowCheckAt 1266 opRowSums1266 = true := by
  cega

/-- The stored value of the row `1267`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1267 : ℕ := slot (256 * 54) 3 opRowBatch158

/-- The row `1267` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1267_check : opRowCheckAt 1267 opRowSums1267 = true := by
  cega

/-- The stored value of the row `1268`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1268 : ℕ := slot (256 * 54) 4 opRowBatch158

/-- The row `1268` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1268_check : opRowCheckAt 1268 opRowSums1268 = true := by
  cega

/-- The stored value of the row `1269`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1269 : ℕ := slot (256 * 54) 5 opRowBatch158

/-- The row `1269` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1269_check : opRowCheckAt 1269 opRowSums1269 = true := by
  cega

/-- The stored value of the row `1270`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1270 : ℕ := slot (256 * 54) 6 opRowBatch158

/-- The row `1270` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1270_check : opRowCheckAt 1270 opRowSums1270 = true := by
  cega

/-- The stored value of the row `1271`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1271 : ℕ := slot (256 * 54) 7 opRowBatch158

/-- The row `1271` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1271_check : opRowCheckAt 1271 opRowSums1271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
