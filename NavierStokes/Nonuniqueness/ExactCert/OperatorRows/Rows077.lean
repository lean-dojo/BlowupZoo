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
# The rows `616` to `623` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `616` to `623` add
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

* `opRowBatch077`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0616` to `opRowSums0623`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0616_check` to `opRowSums0623_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `616` to `623`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch077 : ℕ :=
  computed_nat% (opRowBatchAt 616 8)

/-- The stored value of the row `616`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0616 : ℕ := slot (256 * 54) 0 opRowBatch077

/-- The row `616` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0616_check : opRowCheckAt 616 opRowSums0616 = true := by
  cega

/-- The stored value of the row `617`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0617 : ℕ := slot (256 * 54) 1 opRowBatch077

/-- The row `617` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0617_check : opRowCheckAt 617 opRowSums0617 = true := by
  cega

/-- The stored value of the row `618`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0618 : ℕ := slot (256 * 54) 2 opRowBatch077

/-- The row `618` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0618_check : opRowCheckAt 618 opRowSums0618 = true := by
  cega

/-- The stored value of the row `619`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0619 : ℕ := slot (256 * 54) 3 opRowBatch077

/-- The row `619` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0619_check : opRowCheckAt 619 opRowSums0619 = true := by
  cega

/-- The stored value of the row `620`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0620 : ℕ := slot (256 * 54) 4 opRowBatch077

/-- The row `620` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0620_check : opRowCheckAt 620 opRowSums0620 = true := by
  cega

/-- The stored value of the row `621`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0621 : ℕ := slot (256 * 54) 5 opRowBatch077

/-- The row `621` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0621_check : opRowCheckAt 621 opRowSums0621 = true := by
  cega

/-- The stored value of the row `622`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0622 : ℕ := slot (256 * 54) 6 opRowBatch077

/-- The row `622` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0622_check : opRowCheckAt 622 opRowSums0622 = true := by
  cega

/-- The stored value of the row `623`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0623 : ℕ := slot (256 * 54) 7 opRowBatch077

/-- The row `623` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0623_check : opRowCheckAt 623 opRowSums0623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
