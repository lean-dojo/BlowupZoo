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
# The rows `824` to `831` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `824` to `831` add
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

* `opRowBatch103`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0824` to `opRowSums0831`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0824_check` to `opRowSums0831_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `824` to `831`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch103 : ℕ :=
  computed_nat% (opRowBatchAt 824 8)

/-- The stored value of the row `824`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0824 : ℕ := slot (256 * 54) 0 opRowBatch103

/-- The row `824` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0824_check : opRowCheckAt 824 opRowSums0824 = true := by
  cega

/-- The stored value of the row `825`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0825 : ℕ := slot (256 * 54) 1 opRowBatch103

/-- The row `825` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0825_check : opRowCheckAt 825 opRowSums0825 = true := by
  cega

/-- The stored value of the row `826`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0826 : ℕ := slot (256 * 54) 2 opRowBatch103

/-- The row `826` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0826_check : opRowCheckAt 826 opRowSums0826 = true := by
  cega

/-- The stored value of the row `827`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0827 : ℕ := slot (256 * 54) 3 opRowBatch103

/-- The row `827` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0827_check : opRowCheckAt 827 opRowSums0827 = true := by
  cega

/-- The stored value of the row `828`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0828 : ℕ := slot (256 * 54) 4 opRowBatch103

/-- The row `828` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0828_check : opRowCheckAt 828 opRowSums0828 = true := by
  cega

/-- The stored value of the row `829`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0829 : ℕ := slot (256 * 54) 5 opRowBatch103

/-- The row `829` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0829_check : opRowCheckAt 829 opRowSums0829 = true := by
  cega

/-- The stored value of the row `830`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0830 : ℕ := slot (256 * 54) 6 opRowBatch103

/-- The row `830` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0830_check : opRowCheckAt 830 opRowSums0830 = true := by
  cega

/-- The stored value of the row `831`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0831 : ℕ := slot (256 * 54) 7 opRowBatch103

/-- The row `831` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0831_check : opRowCheckAt 831 opRowSums0831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
