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
# The rows `312` to `319` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `312` to `319` add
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

* `opRowBatch039`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0312` to `opRowSums0319`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0312_check` to `opRowSums0319_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `312` to `319`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch039 : ℕ :=
  computed_nat% (opRowBatchAt 312 8)

/-- The stored value of the row `312`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0312 : ℕ := slot (256 * 54) 0 opRowBatch039

/-- The row `312` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0312_check : opRowCheckAt 312 opRowSums0312 = true := by
  cega

/-- The stored value of the row `313`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0313 : ℕ := slot (256 * 54) 1 opRowBatch039

/-- The row `313` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0313_check : opRowCheckAt 313 opRowSums0313 = true := by
  cega

/-- The stored value of the row `314`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0314 : ℕ := slot (256 * 54) 2 opRowBatch039

/-- The row `314` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0314_check : opRowCheckAt 314 opRowSums0314 = true := by
  cega

/-- The stored value of the row `315`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0315 : ℕ := slot (256 * 54) 3 opRowBatch039

/-- The row `315` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0315_check : opRowCheckAt 315 opRowSums0315 = true := by
  cega

/-- The stored value of the row `316`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0316 : ℕ := slot (256 * 54) 4 opRowBatch039

/-- The row `316` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0316_check : opRowCheckAt 316 opRowSums0316 = true := by
  cega

/-- The stored value of the row `317`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0317 : ℕ := slot (256 * 54) 5 opRowBatch039

/-- The row `317` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0317_check : opRowCheckAt 317 opRowSums0317 = true := by
  cega

/-- The stored value of the row `318`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0318 : ℕ := slot (256 * 54) 6 opRowBatch039

/-- The row `318` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0318_check : opRowCheckAt 318 opRowSums0318 = true := by
  cega

/-- The stored value of the row `319`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0319 : ℕ := slot (256 * 54) 7 opRowBatch039

/-- The row `319` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0319_check : opRowCheckAt 319 opRowSums0319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
