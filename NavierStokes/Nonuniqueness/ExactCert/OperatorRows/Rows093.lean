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
# The rows `744` to `751` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `744` to `751` add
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

* `opRowBatch093`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0744` to `opRowSums0751`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0744_check` to `opRowSums0751_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `744` to `751`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch093 : ℕ :=
  computed_nat% (opRowBatchAt 744 8)

/-- The stored value of the row `744`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0744 : ℕ := slot (256 * 54) 0 opRowBatch093

/-- The row `744` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0744_check : opRowCheckAt 744 opRowSums0744 = true := by
  cega

/-- The stored value of the row `745`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0745 : ℕ := slot (256 * 54) 1 opRowBatch093

/-- The row `745` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0745_check : opRowCheckAt 745 opRowSums0745 = true := by
  cega

/-- The stored value of the row `746`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0746 : ℕ := slot (256 * 54) 2 opRowBatch093

/-- The row `746` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0746_check : opRowCheckAt 746 opRowSums0746 = true := by
  cega

/-- The stored value of the row `747`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0747 : ℕ := slot (256 * 54) 3 opRowBatch093

/-- The row `747` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0747_check : opRowCheckAt 747 opRowSums0747 = true := by
  cega

/-- The stored value of the row `748`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0748 : ℕ := slot (256 * 54) 4 opRowBatch093

/-- The row `748` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0748_check : opRowCheckAt 748 opRowSums0748 = true := by
  cega

/-- The stored value of the row `749`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0749 : ℕ := slot (256 * 54) 5 opRowBatch093

/-- The row `749` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0749_check : opRowCheckAt 749 opRowSums0749 = true := by
  cega

/-- The stored value of the row `750`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0750 : ℕ := slot (256 * 54) 6 opRowBatch093

/-- The row `750` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0750_check : opRowCheckAt 750 opRowSums0750 = true := by
  cega

/-- The stored value of the row `751`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0751 : ℕ := slot (256 * 54) 7 opRowBatch093

/-- The row `751` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0751_check : opRowCheckAt 751 opRowSums0751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
