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
# The rows `416` to `423` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `416` to `423` add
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

* `opRowBatch052`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0416` to `opRowSums0423`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0416_check` to `opRowSums0423_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `416` to `423`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch052 : ℕ :=
  computed_nat% (opRowBatchAt 416 8)

/-- The stored value of the row `416`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0416 : ℕ := slot (256 * 54) 0 opRowBatch052

/-- The row `416` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0416_check : opRowCheckAt 416 opRowSums0416 = true := by
  cega

/-- The stored value of the row `417`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0417 : ℕ := slot (256 * 54) 1 opRowBatch052

/-- The row `417` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0417_check : opRowCheckAt 417 opRowSums0417 = true := by
  cega

/-- The stored value of the row `418`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0418 : ℕ := slot (256 * 54) 2 opRowBatch052

/-- The row `418` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0418_check : opRowCheckAt 418 opRowSums0418 = true := by
  cega

/-- The stored value of the row `419`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0419 : ℕ := slot (256 * 54) 3 opRowBatch052

/-- The row `419` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0419_check : opRowCheckAt 419 opRowSums0419 = true := by
  cega

/-- The stored value of the row `420`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0420 : ℕ := slot (256 * 54) 4 opRowBatch052

/-- The row `420` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0420_check : opRowCheckAt 420 opRowSums0420 = true := by
  cega

/-- The stored value of the row `421`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0421 : ℕ := slot (256 * 54) 5 opRowBatch052

/-- The row `421` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0421_check : opRowCheckAt 421 opRowSums0421 = true := by
  cega

/-- The stored value of the row `422`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0422 : ℕ := slot (256 * 54) 6 opRowBatch052

/-- The row `422` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0422_check : opRowCheckAt 422 opRowSums0422 = true := by
  cega

/-- The stored value of the row `423`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0423 : ℕ := slot (256 * 54) 7 opRowBatch052

/-- The row `423` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0423_check : opRowCheckAt 423 opRowSums0423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
