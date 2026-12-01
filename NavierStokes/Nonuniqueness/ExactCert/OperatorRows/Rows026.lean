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
# The rows `208` to `215` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `208` to `215` add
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

* `opRowBatch026`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0208` to `opRowSums0215`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0208_check` to `opRowSums0215_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `208` to `215`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch026 : ℕ :=
  computed_nat% (opRowBatchAt 208 8)

/-- The stored value of the row `208`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0208 : ℕ := slot (256 * 54) 0 opRowBatch026

/-- The row `208` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0208_check : opRowCheckAt 208 opRowSums0208 = true := by
  cega

/-- The stored value of the row `209`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0209 : ℕ := slot (256 * 54) 1 opRowBatch026

/-- The row `209` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0209_check : opRowCheckAt 209 opRowSums0209 = true := by
  cega

/-- The stored value of the row `210`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0210 : ℕ := slot (256 * 54) 2 opRowBatch026

/-- The row `210` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0210_check : opRowCheckAt 210 opRowSums0210 = true := by
  cega

/-- The stored value of the row `211`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0211 : ℕ := slot (256 * 54) 3 opRowBatch026

/-- The row `211` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0211_check : opRowCheckAt 211 opRowSums0211 = true := by
  cega

/-- The stored value of the row `212`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0212 : ℕ := slot (256 * 54) 4 opRowBatch026

/-- The row `212` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0212_check : opRowCheckAt 212 opRowSums0212 = true := by
  cega

/-- The stored value of the row `213`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0213 : ℕ := slot (256 * 54) 5 opRowBatch026

/-- The row `213` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0213_check : opRowCheckAt 213 opRowSums0213 = true := by
  cega

/-- The stored value of the row `214`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0214 : ℕ := slot (256 * 54) 6 opRowBatch026

/-- The row `214` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0214_check : opRowCheckAt 214 opRowSums0214 = true := by
  cega

/-- The stored value of the row `215`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0215 : ℕ := slot (256 * 54) 7 opRowBatch026

/-- The row `215` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0215_check : opRowCheckAt 215 opRowSums0215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
