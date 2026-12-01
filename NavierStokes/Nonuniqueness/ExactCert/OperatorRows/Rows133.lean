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
# The rows `1064` to `1071` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1064` to `1071` add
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

* `opRowBatch133`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1064` to `opRowSums1071`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1064_check` to `opRowSums1071_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1064` to `1071`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch133 : ℕ :=
  computed_nat% (opRowBatchAt 1064 8)

/-- The stored value of the row `1064`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1064 : ℕ := slot (256 * 54) 0 opRowBatch133

/-- The row `1064` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1064_check : opRowCheckAt 1064 opRowSums1064 = true := by
  cega

/-- The stored value of the row `1065`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1065 : ℕ := slot (256 * 54) 1 opRowBatch133

/-- The row `1065` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1065_check : opRowCheckAt 1065 opRowSums1065 = true := by
  cega

/-- The stored value of the row `1066`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1066 : ℕ := slot (256 * 54) 2 opRowBatch133

/-- The row `1066` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1066_check : opRowCheckAt 1066 opRowSums1066 = true := by
  cega

/-- The stored value of the row `1067`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1067 : ℕ := slot (256 * 54) 3 opRowBatch133

/-- The row `1067` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1067_check : opRowCheckAt 1067 opRowSums1067 = true := by
  cega

/-- The stored value of the row `1068`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1068 : ℕ := slot (256 * 54) 4 opRowBatch133

/-- The row `1068` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1068_check : opRowCheckAt 1068 opRowSums1068 = true := by
  cega

/-- The stored value of the row `1069`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1069 : ℕ := slot (256 * 54) 5 opRowBatch133

/-- The row `1069` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1069_check : opRowCheckAt 1069 opRowSums1069 = true := by
  cega

/-- The stored value of the row `1070`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1070 : ℕ := slot (256 * 54) 6 opRowBatch133

/-- The row `1070` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1070_check : opRowCheckAt 1070 opRowSums1070 = true := by
  cega

/-- The stored value of the row `1071`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1071 : ℕ := slot (256 * 54) 7 opRowBatch133

/-- The row `1071` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1071_check : opRowCheckAt 1071 opRowSums1071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
