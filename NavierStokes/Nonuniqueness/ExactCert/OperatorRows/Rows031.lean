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
# The rows `248` to `255` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `248` to `255` add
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

* `opRowBatch031`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0248` to `opRowSums0255`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0248_check` to `opRowSums0255_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `248` to `255`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch031 : ℕ :=
  computed_nat% (opRowBatchAt 248 8)

/-- The stored value of the row `248`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0248 : ℕ := slot (256 * 54) 0 opRowBatch031

/-- The row `248` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0248_check : opRowCheckAt 248 opRowSums0248 = true := by
  cega

/-- The stored value of the row `249`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0249 : ℕ := slot (256 * 54) 1 opRowBatch031

/-- The row `249` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0249_check : opRowCheckAt 249 opRowSums0249 = true := by
  cega

/-- The stored value of the row `250`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0250 : ℕ := slot (256 * 54) 2 opRowBatch031

/-- The row `250` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0250_check : opRowCheckAt 250 opRowSums0250 = true := by
  cega

/-- The stored value of the row `251`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0251 : ℕ := slot (256 * 54) 3 opRowBatch031

/-- The row `251` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0251_check : opRowCheckAt 251 opRowSums0251 = true := by
  cega

/-- The stored value of the row `252`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0252 : ℕ := slot (256 * 54) 4 opRowBatch031

/-- The row `252` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0252_check : opRowCheckAt 252 opRowSums0252 = true := by
  cega

/-- The stored value of the row `253`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0253 : ℕ := slot (256 * 54) 5 opRowBatch031

/-- The row `253` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0253_check : opRowCheckAt 253 opRowSums0253 = true := by
  cega

/-- The stored value of the row `254`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0254 : ℕ := slot (256 * 54) 6 opRowBatch031

/-- The row `254` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0254_check : opRowCheckAt 254 opRowSums0254 = true := by
  cega

/-- The stored value of the row `255`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0255 : ℕ := slot (256 * 54) 7 opRowBatch031

/-- The row `255` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0255_check : opRowCheckAt 255 opRowSums0255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
