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
# The rows `472` to `479` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `472` to `479` add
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

* `opRowBatch059`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0472` to `opRowSums0479`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0472_check` to `opRowSums0479_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `472` to `479`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch059 : ℕ :=
  computed_nat% (opRowBatchAt 472 8)

/-- The stored value of the row `472`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0472 : ℕ := slot (256 * 54) 0 opRowBatch059

/-- The row `472` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0472_check : opRowCheckAt 472 opRowSums0472 = true := by
  cega

/-- The stored value of the row `473`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0473 : ℕ := slot (256 * 54) 1 opRowBatch059

/-- The row `473` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0473_check : opRowCheckAt 473 opRowSums0473 = true := by
  cega

/-- The stored value of the row `474`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0474 : ℕ := slot (256 * 54) 2 opRowBatch059

/-- The row `474` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0474_check : opRowCheckAt 474 opRowSums0474 = true := by
  cega

/-- The stored value of the row `475`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0475 : ℕ := slot (256 * 54) 3 opRowBatch059

/-- The row `475` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0475_check : opRowCheckAt 475 opRowSums0475 = true := by
  cega

/-- The stored value of the row `476`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0476 : ℕ := slot (256 * 54) 4 opRowBatch059

/-- The row `476` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0476_check : opRowCheckAt 476 opRowSums0476 = true := by
  cega

/-- The stored value of the row `477`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0477 : ℕ := slot (256 * 54) 5 opRowBatch059

/-- The row `477` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0477_check : opRowCheckAt 477 opRowSums0477 = true := by
  cega

/-- The stored value of the row `478`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0478 : ℕ := slot (256 * 54) 6 opRowBatch059

/-- The row `478` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0478_check : opRowCheckAt 478 opRowSums0478 = true := by
  cega

/-- The stored value of the row `479`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0479 : ℕ := slot (256 * 54) 7 opRowBatch059

/-- The row `479` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0479_check : opRowCheckAt 479 opRowSums0479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
