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
# The rows `576` to `583` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `576` to `583` add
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

* `opRowBatch072`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0576` to `opRowSums0583`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0576_check` to `opRowSums0583_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `576` to `583`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch072 : ℕ :=
  computed_nat% (opRowBatchAt 576 8)

/-- The stored value of the row `576`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0576 : ℕ := slot (256 * 54) 0 opRowBatch072

/-- The row `576` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0576_check : opRowCheckAt 576 opRowSums0576 = true := by
  cega

/-- The stored value of the row `577`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0577 : ℕ := slot (256 * 54) 1 opRowBatch072

/-- The row `577` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0577_check : opRowCheckAt 577 opRowSums0577 = true := by
  cega

/-- The stored value of the row `578`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0578 : ℕ := slot (256 * 54) 2 opRowBatch072

/-- The row `578` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0578_check : opRowCheckAt 578 opRowSums0578 = true := by
  cega

/-- The stored value of the row `579`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0579 : ℕ := slot (256 * 54) 3 opRowBatch072

/-- The row `579` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0579_check : opRowCheckAt 579 opRowSums0579 = true := by
  cega

/-- The stored value of the row `580`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0580 : ℕ := slot (256 * 54) 4 opRowBatch072

/-- The row `580` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0580_check : opRowCheckAt 580 opRowSums0580 = true := by
  cega

/-- The stored value of the row `581`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0581 : ℕ := slot (256 * 54) 5 opRowBatch072

/-- The row `581` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0581_check : opRowCheckAt 581 opRowSums0581 = true := by
  cega

/-- The stored value of the row `582`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0582 : ℕ := slot (256 * 54) 6 opRowBatch072

/-- The row `582` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0582_check : opRowCheckAt 582 opRowSums0582 = true := by
  cega

/-- The stored value of the row `583`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0583 : ℕ := slot (256 * 54) 7 opRowBatch072

/-- The row `583` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0583_check : opRowCheckAt 583 opRowSums0583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
