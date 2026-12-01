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
# The rows `504` to `511` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `504` to `511` add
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

* `opRowBatch063`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0504` to `opRowSums0511`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0504_check` to `opRowSums0511_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `504` to `511`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch063 : ℕ :=
  computed_nat% (opRowBatchAt 504 8)

/-- The stored value of the row `504`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0504 : ℕ := slot (256 * 54) 0 opRowBatch063

/-- The row `504` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0504_check : opRowCheckAt 504 opRowSums0504 = true := by
  cega

/-- The stored value of the row `505`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0505 : ℕ := slot (256 * 54) 1 opRowBatch063

/-- The row `505` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0505_check : opRowCheckAt 505 opRowSums0505 = true := by
  cega

/-- The stored value of the row `506`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0506 : ℕ := slot (256 * 54) 2 opRowBatch063

/-- The row `506` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0506_check : opRowCheckAt 506 opRowSums0506 = true := by
  cega

/-- The stored value of the row `507`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0507 : ℕ := slot (256 * 54) 3 opRowBatch063

/-- The row `507` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0507_check : opRowCheckAt 507 opRowSums0507 = true := by
  cega

/-- The stored value of the row `508`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0508 : ℕ := slot (256 * 54) 4 opRowBatch063

/-- The row `508` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0508_check : opRowCheckAt 508 opRowSums0508 = true := by
  cega

/-- The stored value of the row `509`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0509 : ℕ := slot (256 * 54) 5 opRowBatch063

/-- The row `509` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0509_check : opRowCheckAt 509 opRowSums0509 = true := by
  cega

/-- The stored value of the row `510`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0510 : ℕ := slot (256 * 54) 6 opRowBatch063

/-- The row `510` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0510_check : opRowCheckAt 510 opRowSums0510 = true := by
  cega

/-- The stored value of the row `511`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0511 : ℕ := slot (256 * 54) 7 opRowBatch063

/-- The row `511` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0511_check : opRowCheckAt 511 opRowSums0511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
