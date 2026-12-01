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
# The rows `1144` to `1151` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1144` to `1151` add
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

* `opRowBatch143`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1144` to `opRowSums1151`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1144_check` to `opRowSums1151_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1144` to `1151`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch143 : ℕ :=
  computed_nat% (opRowBatchAt 1144 8)

/-- The stored value of the row `1144`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1144 : ℕ := slot (256 * 54) 0 opRowBatch143

/-- The row `1144` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1144_check : opRowCheckAt 1144 opRowSums1144 = true := by
  cega

/-- The stored value of the row `1145`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1145 : ℕ := slot (256 * 54) 1 opRowBatch143

/-- The row `1145` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1145_check : opRowCheckAt 1145 opRowSums1145 = true := by
  cega

/-- The stored value of the row `1146`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1146 : ℕ := slot (256 * 54) 2 opRowBatch143

/-- The row `1146` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1146_check : opRowCheckAt 1146 opRowSums1146 = true := by
  cega

/-- The stored value of the row `1147`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1147 : ℕ := slot (256 * 54) 3 opRowBatch143

/-- The row `1147` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1147_check : opRowCheckAt 1147 opRowSums1147 = true := by
  cega

/-- The stored value of the row `1148`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1148 : ℕ := slot (256 * 54) 4 opRowBatch143

/-- The row `1148` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1148_check : opRowCheckAt 1148 opRowSums1148 = true := by
  cega

/-- The stored value of the row `1149`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1149 : ℕ := slot (256 * 54) 5 opRowBatch143

/-- The row `1149` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1149_check : opRowCheckAt 1149 opRowSums1149 = true := by
  cega

/-- The stored value of the row `1150`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1150 : ℕ := slot (256 * 54) 6 opRowBatch143

/-- The row `1150` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1150_check : opRowCheckAt 1150 opRowSums1150 = true := by
  cega

/-- The stored value of the row `1151`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1151 : ℕ := slot (256 * 54) 7 opRowBatch143

/-- The row `1151` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1151_check : opRowCheckAt 1151 opRowSums1151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
