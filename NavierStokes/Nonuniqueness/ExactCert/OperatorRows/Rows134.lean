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
# The rows `1072` to `1079` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1072` to `1079` add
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

* `opRowBatch134`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1072` to `opRowSums1079`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1072_check` to `opRowSums1079_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1072` to `1079`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch134 : ℕ :=
  computed_nat% (opRowBatchAt 1072 8)

/-- The stored value of the row `1072`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1072 : ℕ := slot (256 * 54) 0 opRowBatch134

/-- The row `1072` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1072_check : opRowCheckAt 1072 opRowSums1072 = true := by
  cega

/-- The stored value of the row `1073`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1073 : ℕ := slot (256 * 54) 1 opRowBatch134

/-- The row `1073` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1073_check : opRowCheckAt 1073 opRowSums1073 = true := by
  cega

/-- The stored value of the row `1074`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1074 : ℕ := slot (256 * 54) 2 opRowBatch134

/-- The row `1074` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1074_check : opRowCheckAt 1074 opRowSums1074 = true := by
  cega

/-- The stored value of the row `1075`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1075 : ℕ := slot (256 * 54) 3 opRowBatch134

/-- The row `1075` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1075_check : opRowCheckAt 1075 opRowSums1075 = true := by
  cega

/-- The stored value of the row `1076`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1076 : ℕ := slot (256 * 54) 4 opRowBatch134

/-- The row `1076` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1076_check : opRowCheckAt 1076 opRowSums1076 = true := by
  cega

/-- The stored value of the row `1077`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1077 : ℕ := slot (256 * 54) 5 opRowBatch134

/-- The row `1077` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1077_check : opRowCheckAt 1077 opRowSums1077 = true := by
  cega

/-- The stored value of the row `1078`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1078 : ℕ := slot (256 * 54) 6 opRowBatch134

/-- The row `1078` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1078_check : opRowCheckAt 1078 opRowSums1078 = true := by
  cega

/-- The stored value of the row `1079`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1079 : ℕ := slot (256 * 54) 7 opRowBatch134

/-- The row `1079` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1079_check : opRowCheckAt 1079 opRowSums1079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
