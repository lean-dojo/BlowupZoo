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
# The rows `176` to `183` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `176` to `183` add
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

* `opRowBatch022`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0176` to `opRowSums0183`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0176_check` to `opRowSums0183_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `176` to `183`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch022 : ℕ :=
  computed_nat% (opRowBatchAt 176 8)

/-- The stored value of the row `176`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0176 : ℕ := slot (256 * 54) 0 opRowBatch022

/-- The row `176` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0176_check : opRowCheckAt 176 opRowSums0176 = true := by
  cega

/-- The stored value of the row `177`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0177 : ℕ := slot (256 * 54) 1 opRowBatch022

/-- The row `177` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0177_check : opRowCheckAt 177 opRowSums0177 = true := by
  cega

/-- The stored value of the row `178`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0178 : ℕ := slot (256 * 54) 2 opRowBatch022

/-- The row `178` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0178_check : opRowCheckAt 178 opRowSums0178 = true := by
  cega

/-- The stored value of the row `179`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0179 : ℕ := slot (256 * 54) 3 opRowBatch022

/-- The row `179` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0179_check : opRowCheckAt 179 opRowSums0179 = true := by
  cega

/-- The stored value of the row `180`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0180 : ℕ := slot (256 * 54) 4 opRowBatch022

/-- The row `180` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0180_check : opRowCheckAt 180 opRowSums0180 = true := by
  cega

/-- The stored value of the row `181`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0181 : ℕ := slot (256 * 54) 5 opRowBatch022

/-- The row `181` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0181_check : opRowCheckAt 181 opRowSums0181 = true := by
  cega

/-- The stored value of the row `182`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0182 : ℕ := slot (256 * 54) 6 opRowBatch022

/-- The row `182` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0182_check : opRowCheckAt 182 opRowSums0182 = true := by
  cega

/-- The stored value of the row `183`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0183 : ℕ := slot (256 * 54) 7 opRowBatch022

/-- The row `183` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0183_check : opRowCheckAt 183 opRowSums0183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
