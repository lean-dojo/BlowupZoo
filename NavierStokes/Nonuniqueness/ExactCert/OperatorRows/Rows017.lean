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
# The rows `136` to `143` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `136` to `143` add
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

* `opRowBatch017`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0136` to `opRowSums0143`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0136_check` to `opRowSums0143_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `136` to `143`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch017 : ℕ :=
  computed_nat% (opRowBatchAt 136 8)

/-- The stored value of the row `136`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0136 : ℕ := slot (256 * 54) 0 opRowBatch017

/-- The row `136` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0136_check : opRowCheckAt 136 opRowSums0136 = true := by
  cega

/-- The stored value of the row `137`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0137 : ℕ := slot (256 * 54) 1 opRowBatch017

/-- The row `137` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0137_check : opRowCheckAt 137 opRowSums0137 = true := by
  cega

/-- The stored value of the row `138`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0138 : ℕ := slot (256 * 54) 2 opRowBatch017

/-- The row `138` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0138_check : opRowCheckAt 138 opRowSums0138 = true := by
  cega

/-- The stored value of the row `139`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0139 : ℕ := slot (256 * 54) 3 opRowBatch017

/-- The row `139` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0139_check : opRowCheckAt 139 opRowSums0139 = true := by
  cega

/-- The stored value of the row `140`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0140 : ℕ := slot (256 * 54) 4 opRowBatch017

/-- The row `140` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0140_check : opRowCheckAt 140 opRowSums0140 = true := by
  cega

/-- The stored value of the row `141`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0141 : ℕ := slot (256 * 54) 5 opRowBatch017

/-- The row `141` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0141_check : opRowCheckAt 141 opRowSums0141 = true := by
  cega

/-- The stored value of the row `142`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0142 : ℕ := slot (256 * 54) 6 opRowBatch017

/-- The row `142` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0142_check : opRowCheckAt 142 opRowSums0142 = true := by
  cega

/-- The stored value of the row `143`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0143 : ℕ := slot (256 * 54) 7 opRowBatch017

/-- The row `143` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0143_check : opRowCheckAt 143 opRowSums0143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
