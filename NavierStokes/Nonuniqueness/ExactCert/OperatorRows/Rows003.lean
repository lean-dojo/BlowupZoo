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
# The rows `24` to `31` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `24` to `31` add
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

* `opRowBatch003`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0024` to `opRowSums0031`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0024_check` to `opRowSums0031_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `24` to `31`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch003 : ℕ :=
  computed_nat% (opRowBatchAt 24 8)

/-- The stored value of the row `24`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0024 : ℕ := slot (256 * 54) 0 opRowBatch003

/-- The row `24` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0024_check : opRowCheckAt 24 opRowSums0024 = true := by
  cega

/-- The stored value of the row `25`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0025 : ℕ := slot (256 * 54) 1 opRowBatch003

/-- The row `25` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0025_check : opRowCheckAt 25 opRowSums0025 = true := by
  cega

/-- The stored value of the row `26`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0026 : ℕ := slot (256 * 54) 2 opRowBatch003

/-- The row `26` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0026_check : opRowCheckAt 26 opRowSums0026 = true := by
  cega

/-- The stored value of the row `27`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0027 : ℕ := slot (256 * 54) 3 opRowBatch003

/-- The row `27` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0027_check : opRowCheckAt 27 opRowSums0027 = true := by
  cega

/-- The stored value of the row `28`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0028 : ℕ := slot (256 * 54) 4 opRowBatch003

/-- The row `28` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0028_check : opRowCheckAt 28 opRowSums0028 = true := by
  cega

/-- The stored value of the row `29`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0029 : ℕ := slot (256 * 54) 5 opRowBatch003

/-- The row `29` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0029_check : opRowCheckAt 29 opRowSums0029 = true := by
  cega

/-- The stored value of the row `30`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0030 : ℕ := slot (256 * 54) 6 opRowBatch003

/-- The row `30` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0030_check : opRowCheckAt 30 opRowSums0030 = true := by
  cega

/-- The stored value of the row `31`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0031 : ℕ := slot (256 * 54) 7 opRowBatch003

/-- The row `31` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0031_check : opRowCheckAt 31 opRowSums0031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
