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
# The rows `656` to `663` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `656` to `663` add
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

* `opRowBatch082`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0656` to `opRowSums0663`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0656_check` to `opRowSums0663_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `656` to `663`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch082 : ℕ :=
  computed_nat% (opRowBatchAt 656 8)

/-- The stored value of the row `656`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0656 : ℕ := slot (256 * 54) 0 opRowBatch082

/-- The row `656` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0656_check : opRowCheckAt 656 opRowSums0656 = true := by
  cega

/-- The stored value of the row `657`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0657 : ℕ := slot (256 * 54) 1 opRowBatch082

/-- The row `657` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0657_check : opRowCheckAt 657 opRowSums0657 = true := by
  cega

/-- The stored value of the row `658`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0658 : ℕ := slot (256 * 54) 2 opRowBatch082

/-- The row `658` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0658_check : opRowCheckAt 658 opRowSums0658 = true := by
  cega

/-- The stored value of the row `659`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0659 : ℕ := slot (256 * 54) 3 opRowBatch082

/-- The row `659` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0659_check : opRowCheckAt 659 opRowSums0659 = true := by
  cega

/-- The stored value of the row `660`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0660 : ℕ := slot (256 * 54) 4 opRowBatch082

/-- The row `660` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0660_check : opRowCheckAt 660 opRowSums0660 = true := by
  cega

/-- The stored value of the row `661`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0661 : ℕ := slot (256 * 54) 5 opRowBatch082

/-- The row `661` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0661_check : opRowCheckAt 661 opRowSums0661 = true := by
  cega

/-- The stored value of the row `662`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0662 : ℕ := slot (256 * 54) 6 opRowBatch082

/-- The row `662` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0662_check : opRowCheckAt 662 opRowSums0662 = true := by
  cega

/-- The stored value of the row `663`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0663 : ℕ := slot (256 * 54) 7 opRowBatch082

/-- The row `663` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0663_check : opRowCheckAt 663 opRowSums0663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
