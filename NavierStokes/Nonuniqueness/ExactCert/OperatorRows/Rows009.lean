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
# The rows `72` to `79` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `72` to `79` add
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

* `opRowBatch009`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0072` to `opRowSums0079`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0072_check` to `opRowSums0079_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `72` to `79`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch009 : ℕ :=
  computed_nat% (opRowBatchAt 72 8)

/-- The stored value of the row `72`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0072 : ℕ := slot (256 * 54) 0 opRowBatch009

/-- The row `72` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0072_check : opRowCheckAt 72 opRowSums0072 = true := by
  cega

/-- The stored value of the row `73`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0073 : ℕ := slot (256 * 54) 1 opRowBatch009

/-- The row `73` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0073_check : opRowCheckAt 73 opRowSums0073 = true := by
  cega

/-- The stored value of the row `74`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0074 : ℕ := slot (256 * 54) 2 opRowBatch009

/-- The row `74` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0074_check : opRowCheckAt 74 opRowSums0074 = true := by
  cega

/-- The stored value of the row `75`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0075 : ℕ := slot (256 * 54) 3 opRowBatch009

/-- The row `75` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0075_check : opRowCheckAt 75 opRowSums0075 = true := by
  cega

/-- The stored value of the row `76`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0076 : ℕ := slot (256 * 54) 4 opRowBatch009

/-- The row `76` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0076_check : opRowCheckAt 76 opRowSums0076 = true := by
  cega

/-- The stored value of the row `77`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0077 : ℕ := slot (256 * 54) 5 opRowBatch009

/-- The row `77` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0077_check : opRowCheckAt 77 opRowSums0077 = true := by
  cega

/-- The stored value of the row `78`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0078 : ℕ := slot (256 * 54) 6 opRowBatch009

/-- The row `78` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0078_check : opRowCheckAt 78 opRowSums0078 = true := by
  cega

/-- The stored value of the row `79`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0079 : ℕ := slot (256 * 54) 7 opRowBatch009

/-- The row `79` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0079_check : opRowCheckAt 79 opRowSums0079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
