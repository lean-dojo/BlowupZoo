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
# The rows `776` to `783` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `776` to `783` add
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

* `opRowBatch097`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0776` to `opRowSums0783`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0776_check` to `opRowSums0783_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `776` to `783`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch097 : ℕ :=
  computed_nat% (opRowBatchAt 776 8)

/-- The stored value of the row `776`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0776 : ℕ := slot (256 * 54) 0 opRowBatch097

/-- The row `776` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0776_check : opRowCheckAt 776 opRowSums0776 = true := by
  cega

/-- The stored value of the row `777`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0777 : ℕ := slot (256 * 54) 1 opRowBatch097

/-- The row `777` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0777_check : opRowCheckAt 777 opRowSums0777 = true := by
  cega

/-- The stored value of the row `778`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0778 : ℕ := slot (256 * 54) 2 opRowBatch097

/-- The row `778` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0778_check : opRowCheckAt 778 opRowSums0778 = true := by
  cega

/-- The stored value of the row `779`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0779 : ℕ := slot (256 * 54) 3 opRowBatch097

/-- The row `779` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0779_check : opRowCheckAt 779 opRowSums0779 = true := by
  cega

/-- The stored value of the row `780`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0780 : ℕ := slot (256 * 54) 4 opRowBatch097

/-- The row `780` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0780_check : opRowCheckAt 780 opRowSums0780 = true := by
  cega

/-- The stored value of the row `781`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0781 : ℕ := slot (256 * 54) 5 opRowBatch097

/-- The row `781` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0781_check : opRowCheckAt 781 opRowSums0781 = true := by
  cega

/-- The stored value of the row `782`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0782 : ℕ := slot (256 * 54) 6 opRowBatch097

/-- The row `782` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0782_check : opRowCheckAt 782 opRowSums0782 = true := by
  cega

/-- The stored value of the row `783`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0783 : ℕ := slot (256 * 54) 7 opRowBatch097

/-- The row `783` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0783_check : opRowCheckAt 783 opRowSums0783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
