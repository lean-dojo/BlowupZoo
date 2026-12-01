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
# The rows `672` to `679` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `672` to `679` add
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

* `opRowBatch084`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0672` to `opRowSums0679`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0672_check` to `opRowSums0679_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `672` to `679`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch084 : ℕ :=
  computed_nat% (opRowBatchAt 672 8)

/-- The stored value of the row `672`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0672 : ℕ := slot (256 * 54) 0 opRowBatch084

/-- The row `672` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0672_check : opRowCheckAt 672 opRowSums0672 = true := by
  cega

/-- The stored value of the row `673`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0673 : ℕ := slot (256 * 54) 1 opRowBatch084

/-- The row `673` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0673_check : opRowCheckAt 673 opRowSums0673 = true := by
  cega

/-- The stored value of the row `674`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0674 : ℕ := slot (256 * 54) 2 opRowBatch084

/-- The row `674` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0674_check : opRowCheckAt 674 opRowSums0674 = true := by
  cega

/-- The stored value of the row `675`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0675 : ℕ := slot (256 * 54) 3 opRowBatch084

/-- The row `675` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0675_check : opRowCheckAt 675 opRowSums0675 = true := by
  cega

/-- The stored value of the row `676`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0676 : ℕ := slot (256 * 54) 4 opRowBatch084

/-- The row `676` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0676_check : opRowCheckAt 676 opRowSums0676 = true := by
  cega

/-- The stored value of the row `677`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0677 : ℕ := slot (256 * 54) 5 opRowBatch084

/-- The row `677` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0677_check : opRowCheckAt 677 opRowSums0677 = true := by
  cega

/-- The stored value of the row `678`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0678 : ℕ := slot (256 * 54) 6 opRowBatch084

/-- The row `678` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0678_check : opRowCheckAt 678 opRowSums0678 = true := by
  cega

/-- The stored value of the row `679`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0679 : ℕ := slot (256 * 54) 7 opRowBatch084

/-- The row `679` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0679_check : opRowCheckAt 679 opRowSums0679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
