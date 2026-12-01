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
# The rows `1256` to `1263` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1256` to `1263` add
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

* `opRowBatch157`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1256` to `opRowSums1263`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1256_check` to `opRowSums1263_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1256` to `1263`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch157 : ℕ :=
  computed_nat% (opRowBatchAt 1256 8)

/-- The stored value of the row `1256`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1256 : ℕ := slot (256 * 54) 0 opRowBatch157

/-- The row `1256` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1256_check : opRowCheckAt 1256 opRowSums1256 = true := by
  cega

/-- The stored value of the row `1257`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1257 : ℕ := slot (256 * 54) 1 opRowBatch157

/-- The row `1257` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1257_check : opRowCheckAt 1257 opRowSums1257 = true := by
  cega

/-- The stored value of the row `1258`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1258 : ℕ := slot (256 * 54) 2 opRowBatch157

/-- The row `1258` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1258_check : opRowCheckAt 1258 opRowSums1258 = true := by
  cega

/-- The stored value of the row `1259`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1259 : ℕ := slot (256 * 54) 3 opRowBatch157

/-- The row `1259` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1259_check : opRowCheckAt 1259 opRowSums1259 = true := by
  cega

/-- The stored value of the row `1260`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1260 : ℕ := slot (256 * 54) 4 opRowBatch157

/-- The row `1260` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1260_check : opRowCheckAt 1260 opRowSums1260 = true := by
  cega

/-- The stored value of the row `1261`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1261 : ℕ := slot (256 * 54) 5 opRowBatch157

/-- The row `1261` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1261_check : opRowCheckAt 1261 opRowSums1261 = true := by
  cega

/-- The stored value of the row `1262`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1262 : ℕ := slot (256 * 54) 6 opRowBatch157

/-- The row `1262` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1262_check : opRowCheckAt 1262 opRowSums1262 = true := by
  cega

/-- The stored value of the row `1263`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1263 : ℕ := slot (256 * 54) 7 opRowBatch157

/-- The row `1263` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1263_check : opRowCheckAt 1263 opRowSums1263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
