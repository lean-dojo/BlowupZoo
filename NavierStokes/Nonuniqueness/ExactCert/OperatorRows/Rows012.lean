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
# The rows `96` to `103` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `96` to `103` add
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

* `opRowBatch012`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0096` to `opRowSums0103`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0096_check` to `opRowSums0103_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `96` to `103`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch012 : ℕ :=
  computed_nat% (opRowBatchAt 96 8)

/-- The stored value of the row `96`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0096 : ℕ := slot (256 * 54) 0 opRowBatch012

/-- The row `96` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0096_check : opRowCheckAt 96 opRowSums0096 = true := by
  cega

/-- The stored value of the row `97`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0097 : ℕ := slot (256 * 54) 1 opRowBatch012

/-- The row `97` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0097_check : opRowCheckAt 97 opRowSums0097 = true := by
  cega

/-- The stored value of the row `98`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0098 : ℕ := slot (256 * 54) 2 opRowBatch012

/-- The row `98` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0098_check : opRowCheckAt 98 opRowSums0098 = true := by
  cega

/-- The stored value of the row `99`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0099 : ℕ := slot (256 * 54) 3 opRowBatch012

/-- The row `99` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0099_check : opRowCheckAt 99 opRowSums0099 = true := by
  cega

/-- The stored value of the row `100`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0100 : ℕ := slot (256 * 54) 4 opRowBatch012

/-- The row `100` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0100_check : opRowCheckAt 100 opRowSums0100 = true := by
  cega

/-- The stored value of the row `101`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0101 : ℕ := slot (256 * 54) 5 opRowBatch012

/-- The row `101` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0101_check : opRowCheckAt 101 opRowSums0101 = true := by
  cega

/-- The stored value of the row `102`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0102 : ℕ := slot (256 * 54) 6 opRowBatch012

/-- The row `102` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0102_check : opRowCheckAt 102 opRowSums0102 = true := by
  cega

/-- The stored value of the row `103`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0103 : ℕ := slot (256 * 54) 7 opRowBatch012

/-- The row `103` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0103_check : opRowCheckAt 103 opRowSums0103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
