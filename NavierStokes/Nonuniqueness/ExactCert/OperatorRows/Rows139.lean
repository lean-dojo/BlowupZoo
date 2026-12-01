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
# The rows `1112` to `1119` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1112` to `1119` add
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

* `opRowBatch139`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1112` to `opRowSums1119`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1112_check` to `opRowSums1119_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1112` to `1119`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch139 : ℕ :=
  computed_nat% (opRowBatchAt 1112 8)

/-- The stored value of the row `1112`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1112 : ℕ := slot (256 * 54) 0 opRowBatch139

/-- The row `1112` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1112_check : opRowCheckAt 1112 opRowSums1112 = true := by
  cega

/-- The stored value of the row `1113`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1113 : ℕ := slot (256 * 54) 1 opRowBatch139

/-- The row `1113` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1113_check : opRowCheckAt 1113 opRowSums1113 = true := by
  cega

/-- The stored value of the row `1114`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1114 : ℕ := slot (256 * 54) 2 opRowBatch139

/-- The row `1114` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1114_check : opRowCheckAt 1114 opRowSums1114 = true := by
  cega

/-- The stored value of the row `1115`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1115 : ℕ := slot (256 * 54) 3 opRowBatch139

/-- The row `1115` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1115_check : opRowCheckAt 1115 opRowSums1115 = true := by
  cega

/-- The stored value of the row `1116`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1116 : ℕ := slot (256 * 54) 4 opRowBatch139

/-- The row `1116` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1116_check : opRowCheckAt 1116 opRowSums1116 = true := by
  cega

/-- The stored value of the row `1117`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1117 : ℕ := slot (256 * 54) 5 opRowBatch139

/-- The row `1117` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1117_check : opRowCheckAt 1117 opRowSums1117 = true := by
  cega

/-- The stored value of the row `1118`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1118 : ℕ := slot (256 * 54) 6 opRowBatch139

/-- The row `1118` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1118_check : opRowCheckAt 1118 opRowSums1118 = true := by
  cega

/-- The stored value of the row `1119`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1119 : ℕ := slot (256 * 54) 7 opRowBatch139

/-- The row `1119` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1119_check : opRowCheckAt 1119 opRowSums1119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
