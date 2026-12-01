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
# The rows `1184` to `1191` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1184` to `1191` add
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

* `opRowBatch148`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1184` to `opRowSums1191`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1184_check` to `opRowSums1191_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1184` to `1191`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch148 : ℕ :=
  computed_nat% (opRowBatchAt 1184 8)

/-- The stored value of the row `1184`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1184 : ℕ := slot (256 * 54) 0 opRowBatch148

/-- The row `1184` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1184_check : opRowCheckAt 1184 opRowSums1184 = true := by
  cega

/-- The stored value of the row `1185`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1185 : ℕ := slot (256 * 54) 1 opRowBatch148

/-- The row `1185` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1185_check : opRowCheckAt 1185 opRowSums1185 = true := by
  cega

/-- The stored value of the row `1186`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1186 : ℕ := slot (256 * 54) 2 opRowBatch148

/-- The row `1186` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1186_check : opRowCheckAt 1186 opRowSums1186 = true := by
  cega

/-- The stored value of the row `1187`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1187 : ℕ := slot (256 * 54) 3 opRowBatch148

/-- The row `1187` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1187_check : opRowCheckAt 1187 opRowSums1187 = true := by
  cega

/-- The stored value of the row `1188`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1188 : ℕ := slot (256 * 54) 4 opRowBatch148

/-- The row `1188` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1188_check : opRowCheckAt 1188 opRowSums1188 = true := by
  cega

/-- The stored value of the row `1189`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1189 : ℕ := slot (256 * 54) 5 opRowBatch148

/-- The row `1189` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1189_check : opRowCheckAt 1189 opRowSums1189 = true := by
  cega

/-- The stored value of the row `1190`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1190 : ℕ := slot (256 * 54) 6 opRowBatch148

/-- The row `1190` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1190_check : opRowCheckAt 1190 opRowSums1190 = true := by
  cega

/-- The stored value of the row `1191`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1191 : ℕ := slot (256 * 54) 7 opRowBatch148

/-- The row `1191` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1191_check : opRowCheckAt 1191 opRowSums1191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
