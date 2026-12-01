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
# The rows `368` to `375` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `368` to `375` add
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

* `opRowBatch046`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0368` to `opRowSums0375`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0368_check` to `opRowSums0375_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `368` to `375`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch046 : ℕ :=
  computed_nat% (opRowBatchAt 368 8)

/-- The stored value of the row `368`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0368 : ℕ := slot (256 * 54) 0 opRowBatch046

/-- The row `368` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0368_check : opRowCheckAt 368 opRowSums0368 = true := by
  cega

/-- The stored value of the row `369`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0369 : ℕ := slot (256 * 54) 1 opRowBatch046

/-- The row `369` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0369_check : opRowCheckAt 369 opRowSums0369 = true := by
  cega

/-- The stored value of the row `370`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0370 : ℕ := slot (256 * 54) 2 opRowBatch046

/-- The row `370` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0370_check : opRowCheckAt 370 opRowSums0370 = true := by
  cega

/-- The stored value of the row `371`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0371 : ℕ := slot (256 * 54) 3 opRowBatch046

/-- The row `371` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0371_check : opRowCheckAt 371 opRowSums0371 = true := by
  cega

/-- The stored value of the row `372`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0372 : ℕ := slot (256 * 54) 4 opRowBatch046

/-- The row `372` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0372_check : opRowCheckAt 372 opRowSums0372 = true := by
  cega

/-- The stored value of the row `373`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0373 : ℕ := slot (256 * 54) 5 opRowBatch046

/-- The row `373` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0373_check : opRowCheckAt 373 opRowSums0373 = true := by
  cega

/-- The stored value of the row `374`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0374 : ℕ := slot (256 * 54) 6 opRowBatch046

/-- The row `374` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0374_check : opRowCheckAt 374 opRowSums0374 = true := by
  cega

/-- The stored value of the row `375`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0375 : ℕ := slot (256 * 54) 7 opRowBatch046

/-- The row `375` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0375_check : opRowCheckAt 375 opRowSums0375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
