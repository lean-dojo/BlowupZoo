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
# The rows `904` to `911` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `904` to `911` add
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

* `opRowBatch113`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0904` to `opRowSums0911`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0904_check` to `opRowSums0911_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `904` to `911`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch113 : ℕ :=
  computed_nat% (opRowBatchAt 904 8)

/-- The stored value of the row `904`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0904 : ℕ := slot (256 * 54) 0 opRowBatch113

/-- The row `904` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0904_check : opRowCheckAt 904 opRowSums0904 = true := by
  cega

/-- The stored value of the row `905`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0905 : ℕ := slot (256 * 54) 1 opRowBatch113

/-- The row `905` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0905_check : opRowCheckAt 905 opRowSums0905 = true := by
  cega

/-- The stored value of the row `906`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0906 : ℕ := slot (256 * 54) 2 opRowBatch113

/-- The row `906` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0906_check : opRowCheckAt 906 opRowSums0906 = true := by
  cega

/-- The stored value of the row `907`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0907 : ℕ := slot (256 * 54) 3 opRowBatch113

/-- The row `907` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0907_check : opRowCheckAt 907 opRowSums0907 = true := by
  cega

/-- The stored value of the row `908`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0908 : ℕ := slot (256 * 54) 4 opRowBatch113

/-- The row `908` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0908_check : opRowCheckAt 908 opRowSums0908 = true := by
  cega

/-- The stored value of the row `909`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0909 : ℕ := slot (256 * 54) 5 opRowBatch113

/-- The row `909` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0909_check : opRowCheckAt 909 opRowSums0909 = true := by
  cega

/-- The stored value of the row `910`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0910 : ℕ := slot (256 * 54) 6 opRowBatch113

/-- The row `910` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0910_check : opRowCheckAt 910 opRowSums0910 = true := by
  cega

/-- The stored value of the row `911`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0911 : ℕ := slot (256 * 54) 7 opRowBatch113

/-- The row `911` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0911_check : opRowCheckAt 911 opRowSums0911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
