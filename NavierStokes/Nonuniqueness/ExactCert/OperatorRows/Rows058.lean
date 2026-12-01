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
# The rows `464` to `471` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `464` to `471` add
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

* `opRowBatch058`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0464` to `opRowSums0471`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0464_check` to `opRowSums0471_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `464` to `471`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch058 : ℕ :=
  computed_nat% (opRowBatchAt 464 8)

/-- The stored value of the row `464`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0464 : ℕ := slot (256 * 54) 0 opRowBatch058

/-- The row `464` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0464_check : opRowCheckAt 464 opRowSums0464 = true := by
  cega

/-- The stored value of the row `465`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0465 : ℕ := slot (256 * 54) 1 opRowBatch058

/-- The row `465` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0465_check : opRowCheckAt 465 opRowSums0465 = true := by
  cega

/-- The stored value of the row `466`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0466 : ℕ := slot (256 * 54) 2 opRowBatch058

/-- The row `466` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0466_check : opRowCheckAt 466 opRowSums0466 = true := by
  cega

/-- The stored value of the row `467`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0467 : ℕ := slot (256 * 54) 3 opRowBatch058

/-- The row `467` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0467_check : opRowCheckAt 467 opRowSums0467 = true := by
  cega

/-- The stored value of the row `468`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0468 : ℕ := slot (256 * 54) 4 opRowBatch058

/-- The row `468` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0468_check : opRowCheckAt 468 opRowSums0468 = true := by
  cega

/-- The stored value of the row `469`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0469 : ℕ := slot (256 * 54) 5 opRowBatch058

/-- The row `469` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0469_check : opRowCheckAt 469 opRowSums0469 = true := by
  cega

/-- The stored value of the row `470`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0470 : ℕ := slot (256 * 54) 6 opRowBatch058

/-- The row `470` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0470_check : opRowCheckAt 470 opRowSums0470 = true := by
  cega

/-- The stored value of the row `471`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0471 : ℕ := slot (256 * 54) 7 opRowBatch058

/-- The row `471` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0471_check : opRowCheckAt 471 opRowSums0471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
