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
# The rows `864` to `871` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `864` to `871` add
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

* `opRowBatch108`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0864` to `opRowSums0871`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0864_check` to `opRowSums0871_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `864` to `871`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch108 : ℕ :=
  computed_nat% (opRowBatchAt 864 8)

/-- The stored value of the row `864`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0864 : ℕ := slot (256 * 54) 0 opRowBatch108

/-- The row `864` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0864_check : opRowCheckAt 864 opRowSums0864 = true := by
  cega

/-- The stored value of the row `865`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0865 : ℕ := slot (256 * 54) 1 opRowBatch108

/-- The row `865` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0865_check : opRowCheckAt 865 opRowSums0865 = true := by
  cega

/-- The stored value of the row `866`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0866 : ℕ := slot (256 * 54) 2 opRowBatch108

/-- The row `866` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0866_check : opRowCheckAt 866 opRowSums0866 = true := by
  cega

/-- The stored value of the row `867`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0867 : ℕ := slot (256 * 54) 3 opRowBatch108

/-- The row `867` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0867_check : opRowCheckAt 867 opRowSums0867 = true := by
  cega

/-- The stored value of the row `868`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0868 : ℕ := slot (256 * 54) 4 opRowBatch108

/-- The row `868` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0868_check : opRowCheckAt 868 opRowSums0868 = true := by
  cega

/-- The stored value of the row `869`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0869 : ℕ := slot (256 * 54) 5 opRowBatch108

/-- The row `869` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0869_check : opRowCheckAt 869 opRowSums0869 = true := by
  cega

/-- The stored value of the row `870`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0870 : ℕ := slot (256 * 54) 6 opRowBatch108

/-- The row `870` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0870_check : opRowCheckAt 870 opRowSums0870 = true := by
  cega

/-- The stored value of the row `871`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0871 : ℕ := slot (256 * 54) 7 opRowBatch108

/-- The row `871` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0871_check : opRowCheckAt 871 opRowSums0871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
