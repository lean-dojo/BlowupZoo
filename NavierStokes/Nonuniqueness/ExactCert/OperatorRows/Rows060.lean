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
# The rows `480` to `487` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `480` to `487` add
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

* `opRowBatch060`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0480` to `opRowSums0487`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0480_check` to `opRowSums0487_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `480` to `487`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch060 : ℕ :=
  computed_nat% (opRowBatchAt 480 8)

/-- The stored value of the row `480`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0480 : ℕ := slot (256 * 54) 0 opRowBatch060

/-- The row `480` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0480_check : opRowCheckAt 480 opRowSums0480 = true := by
  cega

/-- The stored value of the row `481`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0481 : ℕ := slot (256 * 54) 1 opRowBatch060

/-- The row `481` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0481_check : opRowCheckAt 481 opRowSums0481 = true := by
  cega

/-- The stored value of the row `482`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0482 : ℕ := slot (256 * 54) 2 opRowBatch060

/-- The row `482` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0482_check : opRowCheckAt 482 opRowSums0482 = true := by
  cega

/-- The stored value of the row `483`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0483 : ℕ := slot (256 * 54) 3 opRowBatch060

/-- The row `483` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0483_check : opRowCheckAt 483 opRowSums0483 = true := by
  cega

/-- The stored value of the row `484`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0484 : ℕ := slot (256 * 54) 4 opRowBatch060

/-- The row `484` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0484_check : opRowCheckAt 484 opRowSums0484 = true := by
  cega

/-- The stored value of the row `485`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0485 : ℕ := slot (256 * 54) 5 opRowBatch060

/-- The row `485` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0485_check : opRowCheckAt 485 opRowSums0485 = true := by
  cega

/-- The stored value of the row `486`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0486 : ℕ := slot (256 * 54) 6 opRowBatch060

/-- The row `486` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0486_check : opRowCheckAt 486 opRowSums0486 = true := by
  cega

/-- The stored value of the row `487`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0487 : ℕ := slot (256 * 54) 7 opRowBatch060

/-- The row `487` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0487_check : opRowCheckAt 487 opRowSums0487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
