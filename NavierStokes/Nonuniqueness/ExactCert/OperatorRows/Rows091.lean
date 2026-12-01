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
# The rows `728` to `735` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `728` to `735` add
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

* `opRowBatch091`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0728` to `opRowSums0735`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0728_check` to `opRowSums0735_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `728` to `735`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch091 : ℕ :=
  computed_nat% (opRowBatchAt 728 8)

/-- The stored value of the row `728`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0728 : ℕ := slot (256 * 54) 0 opRowBatch091

/-- The row `728` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0728_check : opRowCheckAt 728 opRowSums0728 = true := by
  cega

/-- The stored value of the row `729`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0729 : ℕ := slot (256 * 54) 1 opRowBatch091

/-- The row `729` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0729_check : opRowCheckAt 729 opRowSums0729 = true := by
  cega

/-- The stored value of the row `730`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0730 : ℕ := slot (256 * 54) 2 opRowBatch091

/-- The row `730` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0730_check : opRowCheckAt 730 opRowSums0730 = true := by
  cega

/-- The stored value of the row `731`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0731 : ℕ := slot (256 * 54) 3 opRowBatch091

/-- The row `731` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0731_check : opRowCheckAt 731 opRowSums0731 = true := by
  cega

/-- The stored value of the row `732`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0732 : ℕ := slot (256 * 54) 4 opRowBatch091

/-- The row `732` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0732_check : opRowCheckAt 732 opRowSums0732 = true := by
  cega

/-- The stored value of the row `733`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0733 : ℕ := slot (256 * 54) 5 opRowBatch091

/-- The row `733` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0733_check : opRowCheckAt 733 opRowSums0733 = true := by
  cega

/-- The stored value of the row `734`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0734 : ℕ := slot (256 * 54) 6 opRowBatch091

/-- The row `734` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0734_check : opRowCheckAt 734 opRowSums0734 = true := by
  cega

/-- The stored value of the row `735`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0735 : ℕ := slot (256 * 54) 7 opRowBatch091

/-- The row `735` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0735_check : opRowCheckAt 735 opRowSums0735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
