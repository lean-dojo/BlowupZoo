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
# The rows `816` to `823` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `816` to `823` add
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

* `opRowBatch102`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0816` to `opRowSums0823`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0816_check` to `opRowSums0823_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `816` to `823`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch102 : ℕ :=
  computed_nat% (opRowBatchAt 816 8)

/-- The stored value of the row `816`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0816 : ℕ := slot (256 * 54) 0 opRowBatch102

/-- The row `816` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0816_check : opRowCheckAt 816 opRowSums0816 = true := by
  cega

/-- The stored value of the row `817`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0817 : ℕ := slot (256 * 54) 1 opRowBatch102

/-- The row `817` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0817_check : opRowCheckAt 817 opRowSums0817 = true := by
  cega

/-- The stored value of the row `818`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0818 : ℕ := slot (256 * 54) 2 opRowBatch102

/-- The row `818` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0818_check : opRowCheckAt 818 opRowSums0818 = true := by
  cega

/-- The stored value of the row `819`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0819 : ℕ := slot (256 * 54) 3 opRowBatch102

/-- The row `819` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0819_check : opRowCheckAt 819 opRowSums0819 = true := by
  cega

/-- The stored value of the row `820`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0820 : ℕ := slot (256 * 54) 4 opRowBatch102

/-- The row `820` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0820_check : opRowCheckAt 820 opRowSums0820 = true := by
  cega

/-- The stored value of the row `821`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0821 : ℕ := slot (256 * 54) 5 opRowBatch102

/-- The row `821` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0821_check : opRowCheckAt 821 opRowSums0821 = true := by
  cega

/-- The stored value of the row `822`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0822 : ℕ := slot (256 * 54) 6 opRowBatch102

/-- The row `822` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0822_check : opRowCheckAt 822 opRowSums0822 = true := by
  cega

/-- The stored value of the row `823`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0823 : ℕ := slot (256 * 54) 7 opRowBatch102

/-- The row `823` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0823_check : opRowCheckAt 823 opRowSums0823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
