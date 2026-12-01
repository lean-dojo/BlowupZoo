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
# The rows `1368` to `1375` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1368` to `1375` add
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

* `opRowBatch171`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1368` to `opRowSums1375`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1368_check` to `opRowSums1375_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1368` to `1375`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch171 : ℕ :=
  computed_nat% (opRowBatchAt 1368 8)

/-- The stored value of the row `1368`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1368 : ℕ := slot (256 * 54) 0 opRowBatch171

/-- The row `1368` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1368_check : opRowCheckAt 1368 opRowSums1368 = true := by
  cega

/-- The stored value of the row `1369`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1369 : ℕ := slot (256 * 54) 1 opRowBatch171

/-- The row `1369` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1369_check : opRowCheckAt 1369 opRowSums1369 = true := by
  cega

/-- The stored value of the row `1370`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1370 : ℕ := slot (256 * 54) 2 opRowBatch171

/-- The row `1370` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1370_check : opRowCheckAt 1370 opRowSums1370 = true := by
  cega

/-- The stored value of the row `1371`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1371 : ℕ := slot (256 * 54) 3 opRowBatch171

/-- The row `1371` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1371_check : opRowCheckAt 1371 opRowSums1371 = true := by
  cega

/-- The stored value of the row `1372`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1372 : ℕ := slot (256 * 54) 4 opRowBatch171

/-- The row `1372` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1372_check : opRowCheckAt 1372 opRowSums1372 = true := by
  cega

/-- The stored value of the row `1373`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1373 : ℕ := slot (256 * 54) 5 opRowBatch171

/-- The row `1373` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1373_check : opRowCheckAt 1373 opRowSums1373 = true := by
  cega

/-- The stored value of the row `1374`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1374 : ℕ := slot (256 * 54) 6 opRowBatch171

/-- The row `1374` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1374_check : opRowCheckAt 1374 opRowSums1374 = true := by
  cega

/-- The stored value of the row `1375`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1375 : ℕ := slot (256 * 54) 7 opRowBatch171

/-- The row `1375` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1375_check : opRowCheckAt 1375 opRowSums1375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
