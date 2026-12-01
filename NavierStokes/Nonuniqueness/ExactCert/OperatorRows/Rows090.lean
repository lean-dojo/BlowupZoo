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
# The rows `720` to `727` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `720` to `727` add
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

* `opRowBatch090`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0720` to `opRowSums0727`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0720_check` to `opRowSums0727_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `720` to `727`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch090 : ℕ :=
  computed_nat% (opRowBatchAt 720 8)

/-- The stored value of the row `720`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0720 : ℕ := slot (256 * 54) 0 opRowBatch090

/-- The row `720` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0720_check : opRowCheckAt 720 opRowSums0720 = true := by
  cega

/-- The stored value of the row `721`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0721 : ℕ := slot (256 * 54) 1 opRowBatch090

/-- The row `721` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0721_check : opRowCheckAt 721 opRowSums0721 = true := by
  cega

/-- The stored value of the row `722`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0722 : ℕ := slot (256 * 54) 2 opRowBatch090

/-- The row `722` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0722_check : opRowCheckAt 722 opRowSums0722 = true := by
  cega

/-- The stored value of the row `723`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0723 : ℕ := slot (256 * 54) 3 opRowBatch090

/-- The row `723` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0723_check : opRowCheckAt 723 opRowSums0723 = true := by
  cega

/-- The stored value of the row `724`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0724 : ℕ := slot (256 * 54) 4 opRowBatch090

/-- The row `724` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0724_check : opRowCheckAt 724 opRowSums0724 = true := by
  cega

/-- The stored value of the row `725`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0725 : ℕ := slot (256 * 54) 5 opRowBatch090

/-- The row `725` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0725_check : opRowCheckAt 725 opRowSums0725 = true := by
  cega

/-- The stored value of the row `726`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0726 : ℕ := slot (256 * 54) 6 opRowBatch090

/-- The row `726` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0726_check : opRowCheckAt 726 opRowSums0726 = true := by
  cega

/-- The stored value of the row `727`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0727 : ℕ := slot (256 * 54) 7 opRowBatch090

/-- The row `727` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0727_check : opRowCheckAt 727 opRowSums0727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
