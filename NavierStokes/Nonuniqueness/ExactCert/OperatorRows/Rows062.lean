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
# The rows `496` to `503` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `496` to `503` add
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

* `opRowBatch062`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0496` to `opRowSums0503`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0496_check` to `opRowSums0503_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `496` to `503`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch062 : ℕ :=
  computed_nat% (opRowBatchAt 496 8)

/-- The stored value of the row `496`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0496 : ℕ := slot (256 * 54) 0 opRowBatch062

/-- The row `496` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0496_check : opRowCheckAt 496 opRowSums0496 = true := by
  cega

/-- The stored value of the row `497`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0497 : ℕ := slot (256 * 54) 1 opRowBatch062

/-- The row `497` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0497_check : opRowCheckAt 497 opRowSums0497 = true := by
  cega

/-- The stored value of the row `498`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0498 : ℕ := slot (256 * 54) 2 opRowBatch062

/-- The row `498` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0498_check : opRowCheckAt 498 opRowSums0498 = true := by
  cega

/-- The stored value of the row `499`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0499 : ℕ := slot (256 * 54) 3 opRowBatch062

/-- The row `499` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0499_check : opRowCheckAt 499 opRowSums0499 = true := by
  cega

/-- The stored value of the row `500`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0500 : ℕ := slot (256 * 54) 4 opRowBatch062

/-- The row `500` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0500_check : opRowCheckAt 500 opRowSums0500 = true := by
  cega

/-- The stored value of the row `501`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0501 : ℕ := slot (256 * 54) 5 opRowBatch062

/-- The row `501` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0501_check : opRowCheckAt 501 opRowSums0501 = true := by
  cega

/-- The stored value of the row `502`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0502 : ℕ := slot (256 * 54) 6 opRowBatch062

/-- The row `502` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0502_check : opRowCheckAt 502 opRowSums0502 = true := by
  cega

/-- The stored value of the row `503`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0503 : ℕ := slot (256 * 54) 7 opRowBatch062

/-- The row `503` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0503_check : opRowCheckAt 503 opRowSums0503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
