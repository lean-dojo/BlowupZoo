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
# The rows `272` to `279` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `272` to `279` add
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

* `opRowBatch034`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0272` to `opRowSums0279`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0272_check` to `opRowSums0279_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `272` to `279`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch034 : ℕ :=
  computed_nat% (opRowBatchAt 272 8)

/-- The stored value of the row `272`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0272 : ℕ := slot (256 * 54) 0 opRowBatch034

/-- The row `272` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0272_check : opRowCheckAt 272 opRowSums0272 = true := by
  cega

/-- The stored value of the row `273`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0273 : ℕ := slot (256 * 54) 1 opRowBatch034

/-- The row `273` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0273_check : opRowCheckAt 273 opRowSums0273 = true := by
  cega

/-- The stored value of the row `274`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0274 : ℕ := slot (256 * 54) 2 opRowBatch034

/-- The row `274` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0274_check : opRowCheckAt 274 opRowSums0274 = true := by
  cega

/-- The stored value of the row `275`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0275 : ℕ := slot (256 * 54) 3 opRowBatch034

/-- The row `275` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0275_check : opRowCheckAt 275 opRowSums0275 = true := by
  cega

/-- The stored value of the row `276`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0276 : ℕ := slot (256 * 54) 4 opRowBatch034

/-- The row `276` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0276_check : opRowCheckAt 276 opRowSums0276 = true := by
  cega

/-- The stored value of the row `277`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0277 : ℕ := slot (256 * 54) 5 opRowBatch034

/-- The row `277` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0277_check : opRowCheckAt 277 opRowSums0277 = true := by
  cega

/-- The stored value of the row `278`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0278 : ℕ := slot (256 * 54) 6 opRowBatch034

/-- The row `278` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0278_check : opRowCheckAt 278 opRowSums0278 = true := by
  cega

/-- The stored value of the row `279`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0279 : ℕ := slot (256 * 54) 7 opRowBatch034

/-- The row `279` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0279_check : opRowCheckAt 279 opRowSums0279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
