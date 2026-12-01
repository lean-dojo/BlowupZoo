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
# The rows `712` to `719` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `712` to `719` add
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

* `opRowBatch089`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0712` to `opRowSums0719`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0712_check` to `opRowSums0719_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `712` to `719`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch089 : ℕ :=
  computed_nat% (opRowBatchAt 712 8)

/-- The stored value of the row `712`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0712 : ℕ := slot (256 * 54) 0 opRowBatch089

/-- The row `712` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0712_check : opRowCheckAt 712 opRowSums0712 = true := by
  cega

/-- The stored value of the row `713`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0713 : ℕ := slot (256 * 54) 1 opRowBatch089

/-- The row `713` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0713_check : opRowCheckAt 713 opRowSums0713 = true := by
  cega

/-- The stored value of the row `714`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0714 : ℕ := slot (256 * 54) 2 opRowBatch089

/-- The row `714` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0714_check : opRowCheckAt 714 opRowSums0714 = true := by
  cega

/-- The stored value of the row `715`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0715 : ℕ := slot (256 * 54) 3 opRowBatch089

/-- The row `715` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0715_check : opRowCheckAt 715 opRowSums0715 = true := by
  cega

/-- The stored value of the row `716`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0716 : ℕ := slot (256 * 54) 4 opRowBatch089

/-- The row `716` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0716_check : opRowCheckAt 716 opRowSums0716 = true := by
  cega

/-- The stored value of the row `717`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0717 : ℕ := slot (256 * 54) 5 opRowBatch089

/-- The row `717` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0717_check : opRowCheckAt 717 opRowSums0717 = true := by
  cega

/-- The stored value of the row `718`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0718 : ℕ := slot (256 * 54) 6 opRowBatch089

/-- The row `718` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0718_check : opRowCheckAt 718 opRowSums0718 = true := by
  cega

/-- The stored value of the row `719`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0719 : ℕ := slot (256 * 54) 7 opRowBatch089

/-- The row `719` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0719_check : opRowCheckAt 719 opRowSums0719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
