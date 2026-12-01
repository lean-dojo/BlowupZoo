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
# The rows `1248` to `1255` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1248` to `1255` add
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

* `opRowBatch156`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1248` to `opRowSums1255`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1248_check` to `opRowSums1255_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1248` to `1255`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch156 : ℕ :=
  computed_nat% (opRowBatchAt 1248 8)

/-- The stored value of the row `1248`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1248 : ℕ := slot (256 * 54) 0 opRowBatch156

/-- The row `1248` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1248_check : opRowCheckAt 1248 opRowSums1248 = true := by
  cega

/-- The stored value of the row `1249`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1249 : ℕ := slot (256 * 54) 1 opRowBatch156

/-- The row `1249` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1249_check : opRowCheckAt 1249 opRowSums1249 = true := by
  cega

/-- The stored value of the row `1250`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1250 : ℕ := slot (256 * 54) 2 opRowBatch156

/-- The row `1250` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1250_check : opRowCheckAt 1250 opRowSums1250 = true := by
  cega

/-- The stored value of the row `1251`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1251 : ℕ := slot (256 * 54) 3 opRowBatch156

/-- The row `1251` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1251_check : opRowCheckAt 1251 opRowSums1251 = true := by
  cega

/-- The stored value of the row `1252`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1252 : ℕ := slot (256 * 54) 4 opRowBatch156

/-- The row `1252` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1252_check : opRowCheckAt 1252 opRowSums1252 = true := by
  cega

/-- The stored value of the row `1253`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1253 : ℕ := slot (256 * 54) 5 opRowBatch156

/-- The row `1253` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1253_check : opRowCheckAt 1253 opRowSums1253 = true := by
  cega

/-- The stored value of the row `1254`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1254 : ℕ := slot (256 * 54) 6 opRowBatch156

/-- The row `1254` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1254_check : opRowCheckAt 1254 opRowSums1254 = true := by
  cega

/-- The stored value of the row `1255`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1255 : ℕ := slot (256 * 54) 7 opRowBatch156

/-- The row `1255` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1255_check : opRowCheckAt 1255 opRowSums1255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
