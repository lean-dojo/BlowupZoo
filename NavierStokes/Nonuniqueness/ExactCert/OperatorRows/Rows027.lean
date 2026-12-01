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
# The rows `216` to `223` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `216` to `223` add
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

* `opRowBatch027`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0216` to `opRowSums0223`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0216_check` to `opRowSums0223_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `216` to `223`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch027 : ℕ :=
  computed_nat% (opRowBatchAt 216 8)

/-- The stored value of the row `216`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0216 : ℕ := slot (256 * 54) 0 opRowBatch027

/-- The row `216` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0216_check : opRowCheckAt 216 opRowSums0216 = true := by
  cega

/-- The stored value of the row `217`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0217 : ℕ := slot (256 * 54) 1 opRowBatch027

/-- The row `217` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0217_check : opRowCheckAt 217 opRowSums0217 = true := by
  cega

/-- The stored value of the row `218`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0218 : ℕ := slot (256 * 54) 2 opRowBatch027

/-- The row `218` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0218_check : opRowCheckAt 218 opRowSums0218 = true := by
  cega

/-- The stored value of the row `219`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0219 : ℕ := slot (256 * 54) 3 opRowBatch027

/-- The row `219` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0219_check : opRowCheckAt 219 opRowSums0219 = true := by
  cega

/-- The stored value of the row `220`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0220 : ℕ := slot (256 * 54) 4 opRowBatch027

/-- The row `220` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0220_check : opRowCheckAt 220 opRowSums0220 = true := by
  cega

/-- The stored value of the row `221`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0221 : ℕ := slot (256 * 54) 5 opRowBatch027

/-- The row `221` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0221_check : opRowCheckAt 221 opRowSums0221 = true := by
  cega

/-- The stored value of the row `222`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0222 : ℕ := slot (256 * 54) 6 opRowBatch027

/-- The row `222` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0222_check : opRowCheckAt 222 opRowSums0222 = true := by
  cega

/-- The stored value of the row `223`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0223 : ℕ := slot (256 * 54) 7 opRowBatch027

/-- The row `223` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0223_check : opRowCheckAt 223 opRowSums0223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
