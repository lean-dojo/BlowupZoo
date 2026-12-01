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
# The rows `336` to `343` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `336` to `343` add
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

* `opRowBatch042`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0336` to `opRowSums0343`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0336_check` to `opRowSums0343_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `336` to `343`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch042 : ℕ :=
  computed_nat% (opRowBatchAt 336 8)

/-- The stored value of the row `336`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0336 : ℕ := slot (256 * 54) 0 opRowBatch042

/-- The row `336` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0336_check : opRowCheckAt 336 opRowSums0336 = true := by
  cega

/-- The stored value of the row `337`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0337 : ℕ := slot (256 * 54) 1 opRowBatch042

/-- The row `337` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0337_check : opRowCheckAt 337 opRowSums0337 = true := by
  cega

/-- The stored value of the row `338`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0338 : ℕ := slot (256 * 54) 2 opRowBatch042

/-- The row `338` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0338_check : opRowCheckAt 338 opRowSums0338 = true := by
  cega

/-- The stored value of the row `339`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0339 : ℕ := slot (256 * 54) 3 opRowBatch042

/-- The row `339` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0339_check : opRowCheckAt 339 opRowSums0339 = true := by
  cega

/-- The stored value of the row `340`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0340 : ℕ := slot (256 * 54) 4 opRowBatch042

/-- The row `340` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0340_check : opRowCheckAt 340 opRowSums0340 = true := by
  cega

/-- The stored value of the row `341`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0341 : ℕ := slot (256 * 54) 5 opRowBatch042

/-- The row `341` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0341_check : opRowCheckAt 341 opRowSums0341 = true := by
  cega

/-- The stored value of the row `342`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0342 : ℕ := slot (256 * 54) 6 opRowBatch042

/-- The row `342` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0342_check : opRowCheckAt 342 opRowSums0342 = true := by
  cega

/-- The stored value of the row `343`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0343 : ℕ := slot (256 * 54) 7 opRowBatch042

/-- The row `343` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0343_check : opRowCheckAt 343 opRowSums0343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
