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
# The rows `944` to `951` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `944` to `951` add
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

* `opRowBatch118`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0944` to `opRowSums0951`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0944_check` to `opRowSums0951_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `944` to `951`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch118 : ℕ :=
  computed_nat% (opRowBatchAt 944 8)

/-- The stored value of the row `944`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0944 : ℕ := slot (256 * 54) 0 opRowBatch118

/-- The row `944` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0944_check : opRowCheckAt 944 opRowSums0944 = true := by
  cega

/-- The stored value of the row `945`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0945 : ℕ := slot (256 * 54) 1 opRowBatch118

/-- The row `945` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0945_check : opRowCheckAt 945 opRowSums0945 = true := by
  cega

/-- The stored value of the row `946`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0946 : ℕ := slot (256 * 54) 2 opRowBatch118

/-- The row `946` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0946_check : opRowCheckAt 946 opRowSums0946 = true := by
  cega

/-- The stored value of the row `947`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0947 : ℕ := slot (256 * 54) 3 opRowBatch118

/-- The row `947` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0947_check : opRowCheckAt 947 opRowSums0947 = true := by
  cega

/-- The stored value of the row `948`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0948 : ℕ := slot (256 * 54) 4 opRowBatch118

/-- The row `948` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0948_check : opRowCheckAt 948 opRowSums0948 = true := by
  cega

/-- The stored value of the row `949`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0949 : ℕ := slot (256 * 54) 5 opRowBatch118

/-- The row `949` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0949_check : opRowCheckAt 949 opRowSums0949 = true := by
  cega

/-- The stored value of the row `950`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0950 : ℕ := slot (256 * 54) 6 opRowBatch118

/-- The row `950` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0950_check : opRowCheckAt 950 opRowSums0950 = true := by
  cega

/-- The stored value of the row `951`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0951 : ℕ := slot (256 * 54) 7 opRowBatch118

/-- The row `951` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0951_check : opRowCheckAt 951 opRowSums0951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
