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
# The rows `1136` to `1143` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1136` to `1143` add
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

* `opRowBatch142`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1136` to `opRowSums1143`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1136_check` to `opRowSums1143_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1136` to `1143`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch142 : ℕ :=
  computed_nat% (opRowBatchAt 1136 8)

/-- The stored value of the row `1136`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1136 : ℕ := slot (256 * 54) 0 opRowBatch142

/-- The row `1136` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1136_check : opRowCheckAt 1136 opRowSums1136 = true := by
  cega

/-- The stored value of the row `1137`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1137 : ℕ := slot (256 * 54) 1 opRowBatch142

/-- The row `1137` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1137_check : opRowCheckAt 1137 opRowSums1137 = true := by
  cega

/-- The stored value of the row `1138`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1138 : ℕ := slot (256 * 54) 2 opRowBatch142

/-- The row `1138` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1138_check : opRowCheckAt 1138 opRowSums1138 = true := by
  cega

/-- The stored value of the row `1139`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1139 : ℕ := slot (256 * 54) 3 opRowBatch142

/-- The row `1139` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1139_check : opRowCheckAt 1139 opRowSums1139 = true := by
  cega

/-- The stored value of the row `1140`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1140 : ℕ := slot (256 * 54) 4 opRowBatch142

/-- The row `1140` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1140_check : opRowCheckAt 1140 opRowSums1140 = true := by
  cega

/-- The stored value of the row `1141`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1141 : ℕ := slot (256 * 54) 5 opRowBatch142

/-- The row `1141` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1141_check : opRowCheckAt 1141 opRowSums1141 = true := by
  cega

/-- The stored value of the row `1142`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1142 : ℕ := slot (256 * 54) 6 opRowBatch142

/-- The row `1142` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1142_check : opRowCheckAt 1142 opRowSums1142 = true := by
  cega

/-- The stored value of the row `1143`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1143 : ℕ := slot (256 * 54) 7 opRowBatch142

/-- The row `1143` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1143_check : opRowCheckAt 1143 opRowSums1143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
