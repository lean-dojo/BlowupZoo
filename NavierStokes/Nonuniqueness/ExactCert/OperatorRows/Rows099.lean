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
# The rows `792` to `799` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `792` to `799` add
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

* `opRowBatch099`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0792` to `opRowSums0799`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0792_check` to `opRowSums0799_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `792` to `799`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch099 : ℕ :=
  computed_nat% (opRowBatchAt 792 8)

/-- The stored value of the row `792`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0792 : ℕ := slot (256 * 54) 0 opRowBatch099

/-- The row `792` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0792_check : opRowCheckAt 792 opRowSums0792 = true := by
  cega

/-- The stored value of the row `793`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0793 : ℕ := slot (256 * 54) 1 opRowBatch099

/-- The row `793` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0793_check : opRowCheckAt 793 opRowSums0793 = true := by
  cega

/-- The stored value of the row `794`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0794 : ℕ := slot (256 * 54) 2 opRowBatch099

/-- The row `794` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0794_check : opRowCheckAt 794 opRowSums0794 = true := by
  cega

/-- The stored value of the row `795`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0795 : ℕ := slot (256 * 54) 3 opRowBatch099

/-- The row `795` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0795_check : opRowCheckAt 795 opRowSums0795 = true := by
  cega

/-- The stored value of the row `796`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0796 : ℕ := slot (256 * 54) 4 opRowBatch099

/-- The row `796` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0796_check : opRowCheckAt 796 opRowSums0796 = true := by
  cega

/-- The stored value of the row `797`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0797 : ℕ := slot (256 * 54) 5 opRowBatch099

/-- The row `797` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0797_check : opRowCheckAt 797 opRowSums0797 = true := by
  cega

/-- The stored value of the row `798`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0798 : ℕ := slot (256 * 54) 6 opRowBatch099

/-- The row `798` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0798_check : opRowCheckAt 798 opRowSums0798 = true := by
  cega

/-- The stored value of the row `799`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0799 : ℕ := slot (256 * 54) 7 opRowBatch099

/-- The row `799` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0799_check : opRowCheckAt 799 opRowSums0799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
