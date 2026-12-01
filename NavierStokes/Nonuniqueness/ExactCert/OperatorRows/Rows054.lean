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
# The rows `432` to `439` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `432` to `439` add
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

* `opRowBatch054`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0432` to `opRowSums0439`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0432_check` to `opRowSums0439_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `432` to `439`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch054 : ℕ :=
  computed_nat% (opRowBatchAt 432 8)

/-- The stored value of the row `432`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0432 : ℕ := slot (256 * 54) 0 opRowBatch054

/-- The row `432` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0432_check : opRowCheckAt 432 opRowSums0432 = true := by
  cega

/-- The stored value of the row `433`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0433 : ℕ := slot (256 * 54) 1 opRowBatch054

/-- The row `433` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0433_check : opRowCheckAt 433 opRowSums0433 = true := by
  cega

/-- The stored value of the row `434`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0434 : ℕ := slot (256 * 54) 2 opRowBatch054

/-- The row `434` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0434_check : opRowCheckAt 434 opRowSums0434 = true := by
  cega

/-- The stored value of the row `435`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0435 : ℕ := slot (256 * 54) 3 opRowBatch054

/-- The row `435` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0435_check : opRowCheckAt 435 opRowSums0435 = true := by
  cega

/-- The stored value of the row `436`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0436 : ℕ := slot (256 * 54) 4 opRowBatch054

/-- The row `436` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0436_check : opRowCheckAt 436 opRowSums0436 = true := by
  cega

/-- The stored value of the row `437`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0437 : ℕ := slot (256 * 54) 5 opRowBatch054

/-- The row `437` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0437_check : opRowCheckAt 437 opRowSums0437 = true := by
  cega

/-- The stored value of the row `438`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0438 : ℕ := slot (256 * 54) 6 opRowBatch054

/-- The row `438` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0438_check : opRowCheckAt 438 opRowSums0438 = true := by
  cega

/-- The stored value of the row `439`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0439 : ℕ := slot (256 * 54) 7 opRowBatch054

/-- The row `439` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0439_check : opRowCheckAt 439 opRowSums0439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
