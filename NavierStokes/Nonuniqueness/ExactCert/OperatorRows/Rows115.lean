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
# The rows `920` to `927` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `920` to `927` add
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

* `opRowBatch115`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0920` to `opRowSums0927`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0920_check` to `opRowSums0927_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `920` to `927`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch115 : ℕ :=
  computed_nat% (opRowBatchAt 920 8)

/-- The stored value of the row `920`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0920 : ℕ := slot (256 * 54) 0 opRowBatch115

/-- The row `920` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0920_check : opRowCheckAt 920 opRowSums0920 = true := by
  cega

/-- The stored value of the row `921`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0921 : ℕ := slot (256 * 54) 1 opRowBatch115

/-- The row `921` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0921_check : opRowCheckAt 921 opRowSums0921 = true := by
  cega

/-- The stored value of the row `922`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0922 : ℕ := slot (256 * 54) 2 opRowBatch115

/-- The row `922` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0922_check : opRowCheckAt 922 opRowSums0922 = true := by
  cega

/-- The stored value of the row `923`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0923 : ℕ := slot (256 * 54) 3 opRowBatch115

/-- The row `923` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0923_check : opRowCheckAt 923 opRowSums0923 = true := by
  cega

/-- The stored value of the row `924`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0924 : ℕ := slot (256 * 54) 4 opRowBatch115

/-- The row `924` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0924_check : opRowCheckAt 924 opRowSums0924 = true := by
  cega

/-- The stored value of the row `925`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0925 : ℕ := slot (256 * 54) 5 opRowBatch115

/-- The row `925` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0925_check : opRowCheckAt 925 opRowSums0925 = true := by
  cega

/-- The stored value of the row `926`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0926 : ℕ := slot (256 * 54) 6 opRowBatch115

/-- The row `926` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0926_check : opRowCheckAt 926 opRowSums0926 = true := by
  cega

/-- The stored value of the row `927`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0927 : ℕ := slot (256 * 54) 7 opRowBatch115

/-- The row `927` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0927_check : opRowCheckAt 927 opRowSums0927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
