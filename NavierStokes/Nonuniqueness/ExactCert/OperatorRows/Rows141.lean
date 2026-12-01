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
# The rows `1128` to `1135` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1128` to `1135` add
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

* `opRowBatch141`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1128` to `opRowSums1135`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1128_check` to `opRowSums1135_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1128` to `1135`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch141 : ℕ :=
  computed_nat% (opRowBatchAt 1128 8)

/-- The stored value of the row `1128`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1128 : ℕ := slot (256 * 54) 0 opRowBatch141

/-- The row `1128` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1128_check : opRowCheckAt 1128 opRowSums1128 = true := by
  cega

/-- The stored value of the row `1129`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1129 : ℕ := slot (256 * 54) 1 opRowBatch141

/-- The row `1129` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1129_check : opRowCheckAt 1129 opRowSums1129 = true := by
  cega

/-- The stored value of the row `1130`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1130 : ℕ := slot (256 * 54) 2 opRowBatch141

/-- The row `1130` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1130_check : opRowCheckAt 1130 opRowSums1130 = true := by
  cega

/-- The stored value of the row `1131`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1131 : ℕ := slot (256 * 54) 3 opRowBatch141

/-- The row `1131` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1131_check : opRowCheckAt 1131 opRowSums1131 = true := by
  cega

/-- The stored value of the row `1132`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1132 : ℕ := slot (256 * 54) 4 opRowBatch141

/-- The row `1132` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1132_check : opRowCheckAt 1132 opRowSums1132 = true := by
  cega

/-- The stored value of the row `1133`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1133 : ℕ := slot (256 * 54) 5 opRowBatch141

/-- The row `1133` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1133_check : opRowCheckAt 1133 opRowSums1133 = true := by
  cega

/-- The stored value of the row `1134`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1134 : ℕ := slot (256 * 54) 6 opRowBatch141

/-- The row `1134` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1134_check : opRowCheckAt 1134 opRowSums1134 = true := by
  cega

/-- The stored value of the row `1135`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1135 : ℕ := slot (256 * 54) 7 opRowBatch141

/-- The row `1135` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1135_check : opRowCheckAt 1135 opRowSums1135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
