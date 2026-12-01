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
# The rows `280` to `287` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `280` to `287` add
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

* `opRowBatch035`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0280` to `opRowSums0287`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0280_check` to `opRowSums0287_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `280` to `287`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch035 : ℕ :=
  computed_nat% (opRowBatchAt 280 8)

/-- The stored value of the row `280`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0280 : ℕ := slot (256 * 54) 0 opRowBatch035

/-- The row `280` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0280_check : opRowCheckAt 280 opRowSums0280 = true := by
  cega

/-- The stored value of the row `281`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0281 : ℕ := slot (256 * 54) 1 opRowBatch035

/-- The row `281` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0281_check : opRowCheckAt 281 opRowSums0281 = true := by
  cega

/-- The stored value of the row `282`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0282 : ℕ := slot (256 * 54) 2 opRowBatch035

/-- The row `282` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0282_check : opRowCheckAt 282 opRowSums0282 = true := by
  cega

/-- The stored value of the row `283`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0283 : ℕ := slot (256 * 54) 3 opRowBatch035

/-- The row `283` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0283_check : opRowCheckAt 283 opRowSums0283 = true := by
  cega

/-- The stored value of the row `284`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0284 : ℕ := slot (256 * 54) 4 opRowBatch035

/-- The row `284` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0284_check : opRowCheckAt 284 opRowSums0284 = true := by
  cega

/-- The stored value of the row `285`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0285 : ℕ := slot (256 * 54) 5 opRowBatch035

/-- The row `285` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0285_check : opRowCheckAt 285 opRowSums0285 = true := by
  cega

/-- The stored value of the row `286`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0286 : ℕ := slot (256 * 54) 6 opRowBatch035

/-- The row `286` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0286_check : opRowCheckAt 286 opRowSums0286 = true := by
  cega

/-- The stored value of the row `287`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0287 : ℕ := slot (256 * 54) 7 opRowBatch035

/-- The row `287` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0287_check : opRowCheckAt 287 opRowSums0287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
