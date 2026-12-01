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
# The rows `320` to `327` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `320` to `327` add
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

* `opRowBatch040`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0320` to `opRowSums0327`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0320_check` to `opRowSums0327_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `320` to `327`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch040 : ℕ :=
  computed_nat% (opRowBatchAt 320 8)

/-- The stored value of the row `320`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0320 : ℕ := slot (256 * 54) 0 opRowBatch040

/-- The row `320` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0320_check : opRowCheckAt 320 opRowSums0320 = true := by
  cega

/-- The stored value of the row `321`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0321 : ℕ := slot (256 * 54) 1 opRowBatch040

/-- The row `321` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0321_check : opRowCheckAt 321 opRowSums0321 = true := by
  cega

/-- The stored value of the row `322`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0322 : ℕ := slot (256 * 54) 2 opRowBatch040

/-- The row `322` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0322_check : opRowCheckAt 322 opRowSums0322 = true := by
  cega

/-- The stored value of the row `323`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0323 : ℕ := slot (256 * 54) 3 opRowBatch040

/-- The row `323` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0323_check : opRowCheckAt 323 opRowSums0323 = true := by
  cega

/-- The stored value of the row `324`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0324 : ℕ := slot (256 * 54) 4 opRowBatch040

/-- The row `324` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0324_check : opRowCheckAt 324 opRowSums0324 = true := by
  cega

/-- The stored value of the row `325`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0325 : ℕ := slot (256 * 54) 5 opRowBatch040

/-- The row `325` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0325_check : opRowCheckAt 325 opRowSums0325 = true := by
  cega

/-- The stored value of the row `326`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0326 : ℕ := slot (256 * 54) 6 opRowBatch040

/-- The row `326` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0326_check : opRowCheckAt 326 opRowSums0326 = true := by
  cega

/-- The stored value of the row `327`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0327 : ℕ := slot (256 * 54) 7 opRowBatch040

/-- The row `327` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0327_check : opRowCheckAt 327 opRowSums0327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
