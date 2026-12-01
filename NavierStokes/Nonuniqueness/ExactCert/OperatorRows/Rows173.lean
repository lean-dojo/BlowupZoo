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
# The rows `1384` to `1391` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1384` to `1391` add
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

* `opRowBatch173`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1384` to `opRowSums1391`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1384_check` to `opRowSums1391_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1384` to `1391`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch173 : ℕ :=
  computed_nat% (opRowBatchAt 1384 8)

/-- The stored value of the row `1384`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1384 : ℕ := slot (256 * 54) 0 opRowBatch173

/-- The row `1384` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1384_check : opRowCheckAt 1384 opRowSums1384 = true := by
  cega

/-- The stored value of the row `1385`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1385 : ℕ := slot (256 * 54) 1 opRowBatch173

/-- The row `1385` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1385_check : opRowCheckAt 1385 opRowSums1385 = true := by
  cega

/-- The stored value of the row `1386`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1386 : ℕ := slot (256 * 54) 2 opRowBatch173

/-- The row `1386` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1386_check : opRowCheckAt 1386 opRowSums1386 = true := by
  cega

/-- The stored value of the row `1387`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1387 : ℕ := slot (256 * 54) 3 opRowBatch173

/-- The row `1387` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1387_check : opRowCheckAt 1387 opRowSums1387 = true := by
  cega

/-- The stored value of the row `1388`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1388 : ℕ := slot (256 * 54) 4 opRowBatch173

/-- The row `1388` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1388_check : opRowCheckAt 1388 opRowSums1388 = true := by
  cega

/-- The stored value of the row `1389`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1389 : ℕ := slot (256 * 54) 5 opRowBatch173

/-- The row `1389` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1389_check : opRowCheckAt 1389 opRowSums1389 = true := by
  cega

/-- The stored value of the row `1390`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1390 : ℕ := slot (256 * 54) 6 opRowBatch173

/-- The row `1390` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1390_check : opRowCheckAt 1390 opRowSums1390 = true := by
  cega

/-- The stored value of the row `1391`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1391 : ℕ := slot (256 * 54) 7 opRowBatch173

/-- The row `1391` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1391_check : opRowCheckAt 1391 opRowSums1391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
