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
# The rows `264` to `271` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `264` to `271` add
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

* `opRowBatch033`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0264` to `opRowSums0271`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0264_check` to `opRowSums0271_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `264` to `271`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch033 : ℕ :=
  computed_nat% (opRowBatchAt 264 8)

/-- The stored value of the row `264`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0264 : ℕ := slot (256 * 54) 0 opRowBatch033

/-- The row `264` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0264_check : opRowCheckAt 264 opRowSums0264 = true := by
  cega

/-- The stored value of the row `265`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0265 : ℕ := slot (256 * 54) 1 opRowBatch033

/-- The row `265` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0265_check : opRowCheckAt 265 opRowSums0265 = true := by
  cega

/-- The stored value of the row `266`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0266 : ℕ := slot (256 * 54) 2 opRowBatch033

/-- The row `266` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0266_check : opRowCheckAt 266 opRowSums0266 = true := by
  cega

/-- The stored value of the row `267`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0267 : ℕ := slot (256 * 54) 3 opRowBatch033

/-- The row `267` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0267_check : opRowCheckAt 267 opRowSums0267 = true := by
  cega

/-- The stored value of the row `268`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0268 : ℕ := slot (256 * 54) 4 opRowBatch033

/-- The row `268` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0268_check : opRowCheckAt 268 opRowSums0268 = true := by
  cega

/-- The stored value of the row `269`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0269 : ℕ := slot (256 * 54) 5 opRowBatch033

/-- The row `269` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0269_check : opRowCheckAt 269 opRowSums0269 = true := by
  cega

/-- The stored value of the row `270`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0270 : ℕ := slot (256 * 54) 6 opRowBatch033

/-- The row `270` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0270_check : opRowCheckAt 270 opRowSums0270 = true := by
  cega

/-- The stored value of the row `271`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0271 : ℕ := slot (256 * 54) 7 opRowBatch033

/-- The row `271` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0271_check : opRowCheckAt 271 opRowSums0271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
