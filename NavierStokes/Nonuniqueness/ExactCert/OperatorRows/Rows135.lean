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
# The rows `1080` to `1087` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1080` to `1087` add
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

* `opRowBatch135`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1080` to `opRowSums1087`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1080_check` to `opRowSums1087_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1080` to `1087`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch135 : ℕ :=
  computed_nat% (opRowBatchAt 1080 8)

/-- The stored value of the row `1080`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1080 : ℕ := slot (256 * 54) 0 opRowBatch135

/-- The row `1080` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1080_check : opRowCheckAt 1080 opRowSums1080 = true := by
  cega

/-- The stored value of the row `1081`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1081 : ℕ := slot (256 * 54) 1 opRowBatch135

/-- The row `1081` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1081_check : opRowCheckAt 1081 opRowSums1081 = true := by
  cega

/-- The stored value of the row `1082`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1082 : ℕ := slot (256 * 54) 2 opRowBatch135

/-- The row `1082` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1082_check : opRowCheckAt 1082 opRowSums1082 = true := by
  cega

/-- The stored value of the row `1083`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1083 : ℕ := slot (256 * 54) 3 opRowBatch135

/-- The row `1083` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1083_check : opRowCheckAt 1083 opRowSums1083 = true := by
  cega

/-- The stored value of the row `1084`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1084 : ℕ := slot (256 * 54) 4 opRowBatch135

/-- The row `1084` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1084_check : opRowCheckAt 1084 opRowSums1084 = true := by
  cega

/-- The stored value of the row `1085`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1085 : ℕ := slot (256 * 54) 5 opRowBatch135

/-- The row `1085` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1085_check : opRowCheckAt 1085 opRowSums1085 = true := by
  cega

/-- The stored value of the row `1086`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1086 : ℕ := slot (256 * 54) 6 opRowBatch135

/-- The row `1086` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1086_check : opRowCheckAt 1086 opRowSums1086 = true := by
  cega

/-- The stored value of the row `1087`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1087 : ℕ := slot (256 * 54) 7 opRowBatch135

/-- The row `1087` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1087_check : opRowCheckAt 1087 opRowSums1087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
