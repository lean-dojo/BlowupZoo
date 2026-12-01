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
# The rows `800` to `807` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `800` to `807` add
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

* `opRowBatch100`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0800` to `opRowSums0807`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0800_check` to `opRowSums0807_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `800` to `807`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch100 : ℕ :=
  computed_nat% (opRowBatchAt 800 8)

/-- The stored value of the row `800`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0800 : ℕ := slot (256 * 54) 0 opRowBatch100

/-- The row `800` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0800_check : opRowCheckAt 800 opRowSums0800 = true := by
  cega

/-- The stored value of the row `801`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0801 : ℕ := slot (256 * 54) 1 opRowBatch100

/-- The row `801` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0801_check : opRowCheckAt 801 opRowSums0801 = true := by
  cega

/-- The stored value of the row `802`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0802 : ℕ := slot (256 * 54) 2 opRowBatch100

/-- The row `802` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0802_check : opRowCheckAt 802 opRowSums0802 = true := by
  cega

/-- The stored value of the row `803`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0803 : ℕ := slot (256 * 54) 3 opRowBatch100

/-- The row `803` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0803_check : opRowCheckAt 803 opRowSums0803 = true := by
  cega

/-- The stored value of the row `804`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0804 : ℕ := slot (256 * 54) 4 opRowBatch100

/-- The row `804` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0804_check : opRowCheckAt 804 opRowSums0804 = true := by
  cega

/-- The stored value of the row `805`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0805 : ℕ := slot (256 * 54) 5 opRowBatch100

/-- The row `805` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0805_check : opRowCheckAt 805 opRowSums0805 = true := by
  cega

/-- The stored value of the row `806`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0806 : ℕ := slot (256 * 54) 6 opRowBatch100

/-- The row `806` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0806_check : opRowCheckAt 806 opRowSums0806 = true := by
  cega

/-- The stored value of the row `807`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0807 : ℕ := slot (256 * 54) 7 opRowBatch100

/-- The row `807` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0807_check : opRowCheckAt 807 opRowSums0807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
