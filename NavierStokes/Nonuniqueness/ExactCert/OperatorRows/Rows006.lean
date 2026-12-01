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
# The rows `48` to `55` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `48` to `55` add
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

* `opRowBatch006`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0048` to `opRowSums0055`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0048_check` to `opRowSums0055_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `48` to `55`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch006 : ℕ :=
  computed_nat% (opRowBatchAt 48 8)

/-- The stored value of the row `48`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0048 : ℕ := slot (256 * 54) 0 opRowBatch006

/-- The row `48` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0048_check : opRowCheckAt 48 opRowSums0048 = true := by
  cega

/-- The stored value of the row `49`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0049 : ℕ := slot (256 * 54) 1 opRowBatch006

/-- The row `49` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0049_check : opRowCheckAt 49 opRowSums0049 = true := by
  cega

/-- The stored value of the row `50`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0050 : ℕ := slot (256 * 54) 2 opRowBatch006

/-- The row `50` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0050_check : opRowCheckAt 50 opRowSums0050 = true := by
  cega

/-- The stored value of the row `51`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0051 : ℕ := slot (256 * 54) 3 opRowBatch006

/-- The row `51` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0051_check : opRowCheckAt 51 opRowSums0051 = true := by
  cega

/-- The stored value of the row `52`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0052 : ℕ := slot (256 * 54) 4 opRowBatch006

/-- The row `52` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0052_check : opRowCheckAt 52 opRowSums0052 = true := by
  cega

/-- The stored value of the row `53`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0053 : ℕ := slot (256 * 54) 5 opRowBatch006

/-- The row `53` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0053_check : opRowCheckAt 53 opRowSums0053 = true := by
  cega

/-- The stored value of the row `54`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0054 : ℕ := slot (256 * 54) 6 opRowBatch006

/-- The row `54` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0054_check : opRowCheckAt 54 opRowSums0054 = true := by
  cega

/-- The stored value of the row `55`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0055 : ℕ := slot (256 * 54) 7 opRowBatch006

/-- The row `55` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0055_check : opRowCheckAt 55 opRowSums0055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
