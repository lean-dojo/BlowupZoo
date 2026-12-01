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
# The rows `1176` to `1183` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1176` to `1183` add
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

* `opRowBatch147`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1176` to `opRowSums1183`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1176_check` to `opRowSums1183_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1176` to `1183`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch147 : ℕ :=
  computed_nat% (opRowBatchAt 1176 8)

/-- The stored value of the row `1176`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1176 : ℕ := slot (256 * 54) 0 opRowBatch147

/-- The row `1176` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1176_check : opRowCheckAt 1176 opRowSums1176 = true := by
  cega

/-- The stored value of the row `1177`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1177 : ℕ := slot (256 * 54) 1 opRowBatch147

/-- The row `1177` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1177_check : opRowCheckAt 1177 opRowSums1177 = true := by
  cega

/-- The stored value of the row `1178`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1178 : ℕ := slot (256 * 54) 2 opRowBatch147

/-- The row `1178` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1178_check : opRowCheckAt 1178 opRowSums1178 = true := by
  cega

/-- The stored value of the row `1179`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1179 : ℕ := slot (256 * 54) 3 opRowBatch147

/-- The row `1179` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1179_check : opRowCheckAt 1179 opRowSums1179 = true := by
  cega

/-- The stored value of the row `1180`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1180 : ℕ := slot (256 * 54) 4 opRowBatch147

/-- The row `1180` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1180_check : opRowCheckAt 1180 opRowSums1180 = true := by
  cega

/-- The stored value of the row `1181`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1181 : ℕ := slot (256 * 54) 5 opRowBatch147

/-- The row `1181` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1181_check : opRowCheckAt 1181 opRowSums1181 = true := by
  cega

/-- The stored value of the row `1182`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1182 : ℕ := slot (256 * 54) 6 opRowBatch147

/-- The row `1182` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1182_check : opRowCheckAt 1182 opRowSums1182 = true := by
  cega

/-- The stored value of the row `1183`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1183 : ℕ := slot (256 * 54) 7 opRowBatch147

/-- The row `1183` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1183_check : opRowCheckAt 1183 opRowSums1183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
