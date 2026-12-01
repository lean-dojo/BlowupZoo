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
# The rows `680` to `687` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `680` to `687` add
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

* `opRowBatch085`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0680` to `opRowSums0687`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0680_check` to `opRowSums0687_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `680` to `687`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch085 : ℕ :=
  computed_nat% (opRowBatchAt 680 8)

/-- The stored value of the row `680`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0680 : ℕ := slot (256 * 54) 0 opRowBatch085

/-- The row `680` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0680_check : opRowCheckAt 680 opRowSums0680 = true := by
  cega

/-- The stored value of the row `681`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0681 : ℕ := slot (256 * 54) 1 opRowBatch085

/-- The row `681` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0681_check : opRowCheckAt 681 opRowSums0681 = true := by
  cega

/-- The stored value of the row `682`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0682 : ℕ := slot (256 * 54) 2 opRowBatch085

/-- The row `682` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0682_check : opRowCheckAt 682 opRowSums0682 = true := by
  cega

/-- The stored value of the row `683`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0683 : ℕ := slot (256 * 54) 3 opRowBatch085

/-- The row `683` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0683_check : opRowCheckAt 683 opRowSums0683 = true := by
  cega

/-- The stored value of the row `684`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0684 : ℕ := slot (256 * 54) 4 opRowBatch085

/-- The row `684` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0684_check : opRowCheckAt 684 opRowSums0684 = true := by
  cega

/-- The stored value of the row `685`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0685 : ℕ := slot (256 * 54) 5 opRowBatch085

/-- The row `685` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0685_check : opRowCheckAt 685 opRowSums0685 = true := by
  cega

/-- The stored value of the row `686`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0686 : ℕ := slot (256 * 54) 6 opRowBatch085

/-- The row `686` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0686_check : opRowCheckAt 686 opRowSums0686 = true := by
  cega

/-- The stored value of the row `687`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0687 : ℕ := slot (256 * 54) 7 opRowBatch085

/-- The row `687` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0687_check : opRowCheckAt 687 opRowSums0687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
