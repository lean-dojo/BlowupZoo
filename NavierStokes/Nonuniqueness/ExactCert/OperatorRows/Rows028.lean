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
# The rows `224` to `231` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `224` to `231` add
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

* `opRowBatch028`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0224` to `opRowSums0231`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0224_check` to `opRowSums0231_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `224` to `231`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch028 : ℕ :=
  computed_nat% (opRowBatchAt 224 8)

/-- The stored value of the row `224`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0224 : ℕ := slot (256 * 54) 0 opRowBatch028

/-- The row `224` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0224_check : opRowCheckAt 224 opRowSums0224 = true := by
  cega

/-- The stored value of the row `225`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0225 : ℕ := slot (256 * 54) 1 opRowBatch028

/-- The row `225` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0225_check : opRowCheckAt 225 opRowSums0225 = true := by
  cega

/-- The stored value of the row `226`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0226 : ℕ := slot (256 * 54) 2 opRowBatch028

/-- The row `226` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0226_check : opRowCheckAt 226 opRowSums0226 = true := by
  cega

/-- The stored value of the row `227`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0227 : ℕ := slot (256 * 54) 3 opRowBatch028

/-- The row `227` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0227_check : opRowCheckAt 227 opRowSums0227 = true := by
  cega

/-- The stored value of the row `228`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0228 : ℕ := slot (256 * 54) 4 opRowBatch028

/-- The row `228` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0228_check : opRowCheckAt 228 opRowSums0228 = true := by
  cega

/-- The stored value of the row `229`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0229 : ℕ := slot (256 * 54) 5 opRowBatch028

/-- The row `229` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0229_check : opRowCheckAt 229 opRowSums0229 = true := by
  cega

/-- The stored value of the row `230`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0230 : ℕ := slot (256 * 54) 6 opRowBatch028

/-- The row `230` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0230_check : opRowCheckAt 230 opRowSums0230 = true := by
  cega

/-- The stored value of the row `231`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0231 : ℕ := slot (256 * 54) 7 opRowBatch028

/-- The row `231` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0231_check : opRowCheckAt 231 opRowSums0231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
