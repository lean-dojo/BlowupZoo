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
# The rows `352` to `359` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `352` to `359` add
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

* `opRowBatch044`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0352` to `opRowSums0359`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0352_check` to `opRowSums0359_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `352` to `359`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch044 : ℕ :=
  computed_nat% (opRowBatchAt 352 8)

/-- The stored value of the row `352`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0352 : ℕ := slot (256 * 54) 0 opRowBatch044

/-- The row `352` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0352_check : opRowCheckAt 352 opRowSums0352 = true := by
  cega

/-- The stored value of the row `353`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0353 : ℕ := slot (256 * 54) 1 opRowBatch044

/-- The row `353` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0353_check : opRowCheckAt 353 opRowSums0353 = true := by
  cega

/-- The stored value of the row `354`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0354 : ℕ := slot (256 * 54) 2 opRowBatch044

/-- The row `354` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0354_check : opRowCheckAt 354 opRowSums0354 = true := by
  cega

/-- The stored value of the row `355`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0355 : ℕ := slot (256 * 54) 3 opRowBatch044

/-- The row `355` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0355_check : opRowCheckAt 355 opRowSums0355 = true := by
  cega

/-- The stored value of the row `356`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0356 : ℕ := slot (256 * 54) 4 opRowBatch044

/-- The row `356` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0356_check : opRowCheckAt 356 opRowSums0356 = true := by
  cega

/-- The stored value of the row `357`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0357 : ℕ := slot (256 * 54) 5 opRowBatch044

/-- The row `357` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0357_check : opRowCheckAt 357 opRowSums0357 = true := by
  cega

/-- The stored value of the row `358`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0358 : ℕ := slot (256 * 54) 6 opRowBatch044

/-- The row `358` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0358_check : opRowCheckAt 358 opRowSums0358 = true := by
  cega

/-- The stored value of the row `359`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0359 : ℕ := slot (256 * 54) 7 opRowBatch044

/-- The row `359` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0359_check : opRowCheckAt 359 opRowSums0359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
