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
# The rows `1088` to `1095` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1088` to `1095` add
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

* `opRowBatch136`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1088` to `opRowSums1095`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1088_check` to `opRowSums1095_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1088` to `1095`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch136 : ℕ :=
  computed_nat% (opRowBatchAt 1088 8)

/-- The stored value of the row `1088`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1088 : ℕ := slot (256 * 54) 0 opRowBatch136

/-- The row `1088` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1088_check : opRowCheckAt 1088 opRowSums1088 = true := by
  cega

/-- The stored value of the row `1089`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1089 : ℕ := slot (256 * 54) 1 opRowBatch136

/-- The row `1089` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1089_check : opRowCheckAt 1089 opRowSums1089 = true := by
  cega

/-- The stored value of the row `1090`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1090 : ℕ := slot (256 * 54) 2 opRowBatch136

/-- The row `1090` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1090_check : opRowCheckAt 1090 opRowSums1090 = true := by
  cega

/-- The stored value of the row `1091`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1091 : ℕ := slot (256 * 54) 3 opRowBatch136

/-- The row `1091` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1091_check : opRowCheckAt 1091 opRowSums1091 = true := by
  cega

/-- The stored value of the row `1092`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1092 : ℕ := slot (256 * 54) 4 opRowBatch136

/-- The row `1092` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1092_check : opRowCheckAt 1092 opRowSums1092 = true := by
  cega

/-- The stored value of the row `1093`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1093 : ℕ := slot (256 * 54) 5 opRowBatch136

/-- The row `1093` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1093_check : opRowCheckAt 1093 opRowSums1093 = true := by
  cega

/-- The stored value of the row `1094`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1094 : ℕ := slot (256 * 54) 6 opRowBatch136

/-- The row `1094` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1094_check : opRowCheckAt 1094 opRowSums1094 = true := by
  cega

/-- The stored value of the row `1095`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1095 : ℕ := slot (256 * 54) 7 opRowBatch136

/-- The row `1095` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1095_check : opRowCheckAt 1095 opRowSums1095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
