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
# The rows `528` to `535` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `528` to `535` add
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

* `opRowBatch066`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0528` to `opRowSums0535`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0528_check` to `opRowSums0535_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `528` to `535`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch066 : ℕ :=
  computed_nat% (opRowBatchAt 528 8)

/-- The stored value of the row `528`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0528 : ℕ := slot (256 * 54) 0 opRowBatch066

/-- The row `528` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0528_check : opRowCheckAt 528 opRowSums0528 = true := by
  cega

/-- The stored value of the row `529`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0529 : ℕ := slot (256 * 54) 1 opRowBatch066

/-- The row `529` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0529_check : opRowCheckAt 529 opRowSums0529 = true := by
  cega

/-- The stored value of the row `530`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0530 : ℕ := slot (256 * 54) 2 opRowBatch066

/-- The row `530` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0530_check : opRowCheckAt 530 opRowSums0530 = true := by
  cega

/-- The stored value of the row `531`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0531 : ℕ := slot (256 * 54) 3 opRowBatch066

/-- The row `531` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0531_check : opRowCheckAt 531 opRowSums0531 = true := by
  cega

/-- The stored value of the row `532`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0532 : ℕ := slot (256 * 54) 4 opRowBatch066

/-- The row `532` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0532_check : opRowCheckAt 532 opRowSums0532 = true := by
  cega

/-- The stored value of the row `533`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0533 : ℕ := slot (256 * 54) 5 opRowBatch066

/-- The row `533` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0533_check : opRowCheckAt 533 opRowSums0533 = true := by
  cega

/-- The stored value of the row `534`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0534 : ℕ := slot (256 * 54) 6 opRowBatch066

/-- The row `534` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0534_check : opRowCheckAt 534 opRowSums0534 = true := by
  cega

/-- The stored value of the row `535`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0535 : ℕ := slot (256 * 54) 7 opRowBatch066

/-- The row `535` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0535_check : opRowCheckAt 535 opRowSums0535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
