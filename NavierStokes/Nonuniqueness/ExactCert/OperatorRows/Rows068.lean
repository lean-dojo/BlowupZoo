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
# The rows `544` to `551` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `544` to `551` add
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

* `opRowBatch068`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0544` to `opRowSums0551`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0544_check` to `opRowSums0551_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `544` to `551`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch068 : ℕ :=
  computed_nat% (opRowBatchAt 544 8)

/-- The stored value of the row `544`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0544 : ℕ := slot (256 * 54) 0 opRowBatch068

/-- The row `544` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0544_check : opRowCheckAt 544 opRowSums0544 = true := by
  cega

/-- The stored value of the row `545`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0545 : ℕ := slot (256 * 54) 1 opRowBatch068

/-- The row `545` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0545_check : opRowCheckAt 545 opRowSums0545 = true := by
  cega

/-- The stored value of the row `546`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0546 : ℕ := slot (256 * 54) 2 opRowBatch068

/-- The row `546` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0546_check : opRowCheckAt 546 opRowSums0546 = true := by
  cega

/-- The stored value of the row `547`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0547 : ℕ := slot (256 * 54) 3 opRowBatch068

/-- The row `547` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0547_check : opRowCheckAt 547 opRowSums0547 = true := by
  cega

/-- The stored value of the row `548`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0548 : ℕ := slot (256 * 54) 4 opRowBatch068

/-- The row `548` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0548_check : opRowCheckAt 548 opRowSums0548 = true := by
  cega

/-- The stored value of the row `549`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0549 : ℕ := slot (256 * 54) 5 opRowBatch068

/-- The row `549` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0549_check : opRowCheckAt 549 opRowSums0549 = true := by
  cega

/-- The stored value of the row `550`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0550 : ℕ := slot (256 * 54) 6 opRowBatch068

/-- The row `550` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0550_check : opRowCheckAt 550 opRowSums0550 = true := by
  cega

/-- The stored value of the row `551`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0551 : ℕ := slot (256 * 54) 7 opRowBatch068

/-- The row `551` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0551_check : opRowCheckAt 551 opRowSums0551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
