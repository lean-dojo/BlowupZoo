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
# The rows `1240` to `1247` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1240` to `1247` add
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

* `opRowBatch155`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1240` to `opRowSums1247`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1240_check` to `opRowSums1247_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1240` to `1247`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch155 : ℕ :=
  computed_nat% (opRowBatchAt 1240 8)

/-- The stored value of the row `1240`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1240 : ℕ := slot (256 * 54) 0 opRowBatch155

/-- The row `1240` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1240_check : opRowCheckAt 1240 opRowSums1240 = true := by
  cega

/-- The stored value of the row `1241`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1241 : ℕ := slot (256 * 54) 1 opRowBatch155

/-- The row `1241` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1241_check : opRowCheckAt 1241 opRowSums1241 = true := by
  cega

/-- The stored value of the row `1242`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1242 : ℕ := slot (256 * 54) 2 opRowBatch155

/-- The row `1242` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1242_check : opRowCheckAt 1242 opRowSums1242 = true := by
  cega

/-- The stored value of the row `1243`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1243 : ℕ := slot (256 * 54) 3 opRowBatch155

/-- The row `1243` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1243_check : opRowCheckAt 1243 opRowSums1243 = true := by
  cega

/-- The stored value of the row `1244`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1244 : ℕ := slot (256 * 54) 4 opRowBatch155

/-- The row `1244` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1244_check : opRowCheckAt 1244 opRowSums1244 = true := by
  cega

/-- The stored value of the row `1245`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1245 : ℕ := slot (256 * 54) 5 opRowBatch155

/-- The row `1245` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1245_check : opRowCheckAt 1245 opRowSums1245 = true := by
  cega

/-- The stored value of the row `1246`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1246 : ℕ := slot (256 * 54) 6 opRowBatch155

/-- The row `1246` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1246_check : opRowCheckAt 1246 opRowSums1246 = true := by
  cega

/-- The stored value of the row `1247`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1247 : ℕ := slot (256 * 54) 7 opRowBatch155

/-- The row `1247` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1247_check : opRowCheckAt 1247 opRowSums1247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
