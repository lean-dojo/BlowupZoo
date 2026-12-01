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
# The rows `80` to `87` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `80` to `87` add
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

* `opRowBatch010`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0080` to `opRowSums0087`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0080_check` to `opRowSums0087_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `80` to `87`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch010 : ℕ :=
  computed_nat% (opRowBatchAt 80 8)

/-- The stored value of the row `80`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0080 : ℕ := slot (256 * 54) 0 opRowBatch010

/-- The row `80` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0080_check : opRowCheckAt 80 opRowSums0080 = true := by
  cega

/-- The stored value of the row `81`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0081 : ℕ := slot (256 * 54) 1 opRowBatch010

/-- The row `81` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0081_check : opRowCheckAt 81 opRowSums0081 = true := by
  cega

/-- The stored value of the row `82`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0082 : ℕ := slot (256 * 54) 2 opRowBatch010

/-- The row `82` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0082_check : opRowCheckAt 82 opRowSums0082 = true := by
  cega

/-- The stored value of the row `83`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0083 : ℕ := slot (256 * 54) 3 opRowBatch010

/-- The row `83` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0083_check : opRowCheckAt 83 opRowSums0083 = true := by
  cega

/-- The stored value of the row `84`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0084 : ℕ := slot (256 * 54) 4 opRowBatch010

/-- The row `84` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0084_check : opRowCheckAt 84 opRowSums0084 = true := by
  cega

/-- The stored value of the row `85`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0085 : ℕ := slot (256 * 54) 5 opRowBatch010

/-- The row `85` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0085_check : opRowCheckAt 85 opRowSums0085 = true := by
  cega

/-- The stored value of the row `86`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0086 : ℕ := slot (256 * 54) 6 opRowBatch010

/-- The row `86` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0086_check : opRowCheckAt 86 opRowSums0086 = true := by
  cega

/-- The stored value of the row `87`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0087 : ℕ := slot (256 * 54) 7 opRowBatch010

/-- The row `87` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0087_check : opRowCheckAt 87 opRowSums0087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
