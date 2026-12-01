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
# The rows `568` to `575` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `568` to `575` add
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

* `opRowBatch071`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0568` to `opRowSums0575`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0568_check` to `opRowSums0575_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `568` to `575`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch071 : ℕ :=
  computed_nat% (opRowBatchAt 568 8)

/-- The stored value of the row `568`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0568 : ℕ := slot (256 * 54) 0 opRowBatch071

/-- The row `568` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0568_check : opRowCheckAt 568 opRowSums0568 = true := by
  cega

/-- The stored value of the row `569`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0569 : ℕ := slot (256 * 54) 1 opRowBatch071

/-- The row `569` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0569_check : opRowCheckAt 569 opRowSums0569 = true := by
  cega

/-- The stored value of the row `570`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0570 : ℕ := slot (256 * 54) 2 opRowBatch071

/-- The row `570` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0570_check : opRowCheckAt 570 opRowSums0570 = true := by
  cega

/-- The stored value of the row `571`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0571 : ℕ := slot (256 * 54) 3 opRowBatch071

/-- The row `571` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0571_check : opRowCheckAt 571 opRowSums0571 = true := by
  cega

/-- The stored value of the row `572`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0572 : ℕ := slot (256 * 54) 4 opRowBatch071

/-- The row `572` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0572_check : opRowCheckAt 572 opRowSums0572 = true := by
  cega

/-- The stored value of the row `573`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0573 : ℕ := slot (256 * 54) 5 opRowBatch071

/-- The row `573` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0573_check : opRowCheckAt 573 opRowSums0573 = true := by
  cega

/-- The stored value of the row `574`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0574 : ℕ := slot (256 * 54) 6 opRowBatch071

/-- The row `574` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0574_check : opRowCheckAt 574 opRowSums0574 = true := by
  cega

/-- The stored value of the row `575`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0575 : ℕ := slot (256 * 54) 7 opRowBatch071

/-- The row `575` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0575_check : opRowCheckAt 575 opRowSums0575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
