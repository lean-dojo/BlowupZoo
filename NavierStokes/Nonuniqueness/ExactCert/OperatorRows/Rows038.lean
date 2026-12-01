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
# The rows `304` to `311` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `304` to `311` add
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

* `opRowBatch038`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0304` to `opRowSums0311`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0304_check` to `opRowSums0311_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `304` to `311`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch038 : ℕ :=
  computed_nat% (opRowBatchAt 304 8)

/-- The stored value of the row `304`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0304 : ℕ := slot (256 * 54) 0 opRowBatch038

/-- The row `304` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0304_check : opRowCheckAt 304 opRowSums0304 = true := by
  cega

/-- The stored value of the row `305`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0305 : ℕ := slot (256 * 54) 1 opRowBatch038

/-- The row `305` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0305_check : opRowCheckAt 305 opRowSums0305 = true := by
  cega

/-- The stored value of the row `306`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0306 : ℕ := slot (256 * 54) 2 opRowBatch038

/-- The row `306` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0306_check : opRowCheckAt 306 opRowSums0306 = true := by
  cega

/-- The stored value of the row `307`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0307 : ℕ := slot (256 * 54) 3 opRowBatch038

/-- The row `307` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0307_check : opRowCheckAt 307 opRowSums0307 = true := by
  cega

/-- The stored value of the row `308`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0308 : ℕ := slot (256 * 54) 4 opRowBatch038

/-- The row `308` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0308_check : opRowCheckAt 308 opRowSums0308 = true := by
  cega

/-- The stored value of the row `309`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0309 : ℕ := slot (256 * 54) 5 opRowBatch038

/-- The row `309` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0309_check : opRowCheckAt 309 opRowSums0309 = true := by
  cega

/-- The stored value of the row `310`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0310 : ℕ := slot (256 * 54) 6 opRowBatch038

/-- The row `310` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0310_check : opRowCheckAt 310 opRowSums0310 = true := by
  cega

/-- The stored value of the row `311`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0311 : ℕ := slot (256 * 54) 7 opRowBatch038

/-- The row `311` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0311_check : opRowCheckAt 311 opRowSums0311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
