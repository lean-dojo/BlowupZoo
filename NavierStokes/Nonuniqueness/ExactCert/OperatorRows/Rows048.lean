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
# The rows `384` to `391` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `384` to `391` add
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

* `opRowBatch048`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0384` to `opRowSums0391`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0384_check` to `opRowSums0391_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `384` to `391`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch048 : ℕ :=
  computed_nat% (opRowBatchAt 384 8)

/-- The stored value of the row `384`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0384 : ℕ := slot (256 * 54) 0 opRowBatch048

/-- The row `384` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0384_check : opRowCheckAt 384 opRowSums0384 = true := by
  cega

/-- The stored value of the row `385`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0385 : ℕ := slot (256 * 54) 1 opRowBatch048

/-- The row `385` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0385_check : opRowCheckAt 385 opRowSums0385 = true := by
  cega

/-- The stored value of the row `386`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0386 : ℕ := slot (256 * 54) 2 opRowBatch048

/-- The row `386` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0386_check : opRowCheckAt 386 opRowSums0386 = true := by
  cega

/-- The stored value of the row `387`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0387 : ℕ := slot (256 * 54) 3 opRowBatch048

/-- The row `387` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0387_check : opRowCheckAt 387 opRowSums0387 = true := by
  cega

/-- The stored value of the row `388`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0388 : ℕ := slot (256 * 54) 4 opRowBatch048

/-- The row `388` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0388_check : opRowCheckAt 388 opRowSums0388 = true := by
  cega

/-- The stored value of the row `389`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0389 : ℕ := slot (256 * 54) 5 opRowBatch048

/-- The row `389` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0389_check : opRowCheckAt 389 opRowSums0389 = true := by
  cega

/-- The stored value of the row `390`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0390 : ℕ := slot (256 * 54) 6 opRowBatch048

/-- The row `390` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0390_check : opRowCheckAt 390 opRowSums0390 = true := by
  cega

/-- The stored value of the row `391`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0391 : ℕ := slot (256 * 54) 7 opRowBatch048

/-- The row `391` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0391_check : opRowCheckAt 391 opRowSums0391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
