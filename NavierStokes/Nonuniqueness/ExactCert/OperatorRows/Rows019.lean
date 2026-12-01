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
# The rows `152` to `159` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `152` to `159` add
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

* `opRowBatch019`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0152` to `opRowSums0159`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0152_check` to `opRowSums0159_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `152` to `159`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch019 : ℕ :=
  computed_nat% (opRowBatchAt 152 8)

/-- The stored value of the row `152`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0152 : ℕ := slot (256 * 54) 0 opRowBatch019

/-- The row `152` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0152_check : opRowCheckAt 152 opRowSums0152 = true := by
  cega

/-- The stored value of the row `153`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0153 : ℕ := slot (256 * 54) 1 opRowBatch019

/-- The row `153` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0153_check : opRowCheckAt 153 opRowSums0153 = true := by
  cega

/-- The stored value of the row `154`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0154 : ℕ := slot (256 * 54) 2 opRowBatch019

/-- The row `154` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0154_check : opRowCheckAt 154 opRowSums0154 = true := by
  cega

/-- The stored value of the row `155`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0155 : ℕ := slot (256 * 54) 3 opRowBatch019

/-- The row `155` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0155_check : opRowCheckAt 155 opRowSums0155 = true := by
  cega

/-- The stored value of the row `156`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0156 : ℕ := slot (256 * 54) 4 opRowBatch019

/-- The row `156` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0156_check : opRowCheckAt 156 opRowSums0156 = true := by
  cega

/-- The stored value of the row `157`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0157 : ℕ := slot (256 * 54) 5 opRowBatch019

/-- The row `157` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0157_check : opRowCheckAt 157 opRowSums0157 = true := by
  cega

/-- The stored value of the row `158`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0158 : ℕ := slot (256 * 54) 6 opRowBatch019

/-- The row `158` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0158_check : opRowCheckAt 158 opRowSums0158 = true := by
  cega

/-- The stored value of the row `159`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0159 : ℕ := slot (256 * 54) 7 opRowBatch019

/-- The row `159` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0159_check : opRowCheckAt 159 opRowSums0159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
