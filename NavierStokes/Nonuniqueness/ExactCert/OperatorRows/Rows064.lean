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
# The rows `512` to `519` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `512` to `519` add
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

* `opRowBatch064`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0512` to `opRowSums0519`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0512_check` to `opRowSums0519_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `512` to `519`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch064 : ℕ :=
  computed_nat% (opRowBatchAt 512 8)

/-- The stored value of the row `512`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0512 : ℕ := slot (256 * 54) 0 opRowBatch064

/-- The row `512` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0512_check : opRowCheckAt 512 opRowSums0512 = true := by
  cega

/-- The stored value of the row `513`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0513 : ℕ := slot (256 * 54) 1 opRowBatch064

/-- The row `513` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0513_check : opRowCheckAt 513 opRowSums0513 = true := by
  cega

/-- The stored value of the row `514`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0514 : ℕ := slot (256 * 54) 2 opRowBatch064

/-- The row `514` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0514_check : opRowCheckAt 514 opRowSums0514 = true := by
  cega

/-- The stored value of the row `515`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0515 : ℕ := slot (256 * 54) 3 opRowBatch064

/-- The row `515` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0515_check : opRowCheckAt 515 opRowSums0515 = true := by
  cega

/-- The stored value of the row `516`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0516 : ℕ := slot (256 * 54) 4 opRowBatch064

/-- The row `516` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0516_check : opRowCheckAt 516 opRowSums0516 = true := by
  cega

/-- The stored value of the row `517`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0517 : ℕ := slot (256 * 54) 5 opRowBatch064

/-- The row `517` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0517_check : opRowCheckAt 517 opRowSums0517 = true := by
  cega

/-- The stored value of the row `518`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0518 : ℕ := slot (256 * 54) 6 opRowBatch064

/-- The row `518` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0518_check : opRowCheckAt 518 opRowSums0518 = true := by
  cega

/-- The stored value of the row `519`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0519 : ℕ := slot (256 * 54) 7 opRowBatch064

/-- The row `519` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0519_check : opRowCheckAt 519 opRowSums0519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
