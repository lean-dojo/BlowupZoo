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
# The rows `1008` to `1015` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1008` to `1015` add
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

* `opRowBatch126`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1008` to `opRowSums1015`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1008_check` to `opRowSums1015_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1008` to `1015`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch126 : ℕ :=
  computed_nat% (opRowBatchAt 1008 8)

/-- The stored value of the row `1008`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1008 : ℕ := slot (256 * 54) 0 opRowBatch126

/-- The row `1008` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1008_check : opRowCheckAt 1008 opRowSums1008 = true := by
  cega

/-- The stored value of the row `1009`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1009 : ℕ := slot (256 * 54) 1 opRowBatch126

/-- The row `1009` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1009_check : opRowCheckAt 1009 opRowSums1009 = true := by
  cega

/-- The stored value of the row `1010`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1010 : ℕ := slot (256 * 54) 2 opRowBatch126

/-- The row `1010` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1010_check : opRowCheckAt 1010 opRowSums1010 = true := by
  cega

/-- The stored value of the row `1011`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1011 : ℕ := slot (256 * 54) 3 opRowBatch126

/-- The row `1011` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1011_check : opRowCheckAt 1011 opRowSums1011 = true := by
  cega

/-- The stored value of the row `1012`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1012 : ℕ := slot (256 * 54) 4 opRowBatch126

/-- The row `1012` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1012_check : opRowCheckAt 1012 opRowSums1012 = true := by
  cega

/-- The stored value of the row `1013`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1013 : ℕ := slot (256 * 54) 5 opRowBatch126

/-- The row `1013` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1013_check : opRowCheckAt 1013 opRowSums1013 = true := by
  cega

/-- The stored value of the row `1014`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1014 : ℕ := slot (256 * 54) 6 opRowBatch126

/-- The row `1014` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1014_check : opRowCheckAt 1014 opRowSums1014 = true := by
  cega

/-- The stored value of the row `1015`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1015 : ℕ := slot (256 * 54) 7 opRowBatch126

/-- The row `1015` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1015_check : opRowCheckAt 1015 opRowSums1015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
