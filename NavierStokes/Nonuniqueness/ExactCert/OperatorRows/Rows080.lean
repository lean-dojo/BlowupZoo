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
# The rows `640` to `647` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `640` to `647` add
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

* `opRowBatch080`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0640` to `opRowSums0647`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0640_check` to `opRowSums0647_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `640` to `647`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch080 : ℕ :=
  computed_nat% (opRowBatchAt 640 8)

/-- The stored value of the row `640`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0640 : ℕ := slot (256 * 54) 0 opRowBatch080

/-- The row `640` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0640_check : opRowCheckAt 640 opRowSums0640 = true := by
  cega

/-- The stored value of the row `641`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0641 : ℕ := slot (256 * 54) 1 opRowBatch080

/-- The row `641` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0641_check : opRowCheckAt 641 opRowSums0641 = true := by
  cega

/-- The stored value of the row `642`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0642 : ℕ := slot (256 * 54) 2 opRowBatch080

/-- The row `642` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0642_check : opRowCheckAt 642 opRowSums0642 = true := by
  cega

/-- The stored value of the row `643`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0643 : ℕ := slot (256 * 54) 3 opRowBatch080

/-- The row `643` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0643_check : opRowCheckAt 643 opRowSums0643 = true := by
  cega

/-- The stored value of the row `644`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0644 : ℕ := slot (256 * 54) 4 opRowBatch080

/-- The row `644` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0644_check : opRowCheckAt 644 opRowSums0644 = true := by
  cega

/-- The stored value of the row `645`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0645 : ℕ := slot (256 * 54) 5 opRowBatch080

/-- The row `645` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0645_check : opRowCheckAt 645 opRowSums0645 = true := by
  cega

/-- The stored value of the row `646`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0646 : ℕ := slot (256 * 54) 6 opRowBatch080

/-- The row `646` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0646_check : opRowCheckAt 646 opRowSums0646 = true := by
  cega

/-- The stored value of the row `647`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0647 : ℕ := slot (256 * 54) 7 opRowBatch080

/-- The row `647` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0647_check : opRowCheckAt 647 opRowSums0647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
