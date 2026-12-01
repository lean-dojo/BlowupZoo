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
# The rows `1160` to `1167` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1160` to `1167` add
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

* `opRowBatch145`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1160` to `opRowSums1167`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1160_check` to `opRowSums1167_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1160` to `1167`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch145 : ℕ :=
  computed_nat% (opRowBatchAt 1160 8)

/-- The stored value of the row `1160`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1160 : ℕ := slot (256 * 54) 0 opRowBatch145

/-- The row `1160` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1160_check : opRowCheckAt 1160 opRowSums1160 = true := by
  cega

/-- The stored value of the row `1161`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1161 : ℕ := slot (256 * 54) 1 opRowBatch145

/-- The row `1161` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1161_check : opRowCheckAt 1161 opRowSums1161 = true := by
  cega

/-- The stored value of the row `1162`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1162 : ℕ := slot (256 * 54) 2 opRowBatch145

/-- The row `1162` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1162_check : opRowCheckAt 1162 opRowSums1162 = true := by
  cega

/-- The stored value of the row `1163`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1163 : ℕ := slot (256 * 54) 3 opRowBatch145

/-- The row `1163` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1163_check : opRowCheckAt 1163 opRowSums1163 = true := by
  cega

/-- The stored value of the row `1164`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1164 : ℕ := slot (256 * 54) 4 opRowBatch145

/-- The row `1164` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1164_check : opRowCheckAt 1164 opRowSums1164 = true := by
  cega

/-- The stored value of the row `1165`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1165 : ℕ := slot (256 * 54) 5 opRowBatch145

/-- The row `1165` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1165_check : opRowCheckAt 1165 opRowSums1165 = true := by
  cega

/-- The stored value of the row `1166`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1166 : ℕ := slot (256 * 54) 6 opRowBatch145

/-- The row `1166` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1166_check : opRowCheckAt 1166 opRowSums1166 = true := by
  cega

/-- The stored value of the row `1167`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1167 : ℕ := slot (256 * 54) 7 opRowBatch145

/-- The row `1167` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1167_check : opRowCheckAt 1167 opRowSums1167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
