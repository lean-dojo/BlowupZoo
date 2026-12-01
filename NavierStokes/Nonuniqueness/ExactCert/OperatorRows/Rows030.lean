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
# The rows `240` to `247` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `240` to `247` add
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

* `opRowBatch030`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0240` to `opRowSums0247`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0240_check` to `opRowSums0247_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `240` to `247`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch030 : ℕ :=
  computed_nat% (opRowBatchAt 240 8)

/-- The stored value of the row `240`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0240 : ℕ := slot (256 * 54) 0 opRowBatch030

/-- The row `240` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0240_check : opRowCheckAt 240 opRowSums0240 = true := by
  cega

/-- The stored value of the row `241`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0241 : ℕ := slot (256 * 54) 1 opRowBatch030

/-- The row `241` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0241_check : opRowCheckAt 241 opRowSums0241 = true := by
  cega

/-- The stored value of the row `242`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0242 : ℕ := slot (256 * 54) 2 opRowBatch030

/-- The row `242` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0242_check : opRowCheckAt 242 opRowSums0242 = true := by
  cega

/-- The stored value of the row `243`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0243 : ℕ := slot (256 * 54) 3 opRowBatch030

/-- The row `243` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0243_check : opRowCheckAt 243 opRowSums0243 = true := by
  cega

/-- The stored value of the row `244`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0244 : ℕ := slot (256 * 54) 4 opRowBatch030

/-- The row `244` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0244_check : opRowCheckAt 244 opRowSums0244 = true := by
  cega

/-- The stored value of the row `245`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0245 : ℕ := slot (256 * 54) 5 opRowBatch030

/-- The row `245` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0245_check : opRowCheckAt 245 opRowSums0245 = true := by
  cega

/-- The stored value of the row `246`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0246 : ℕ := slot (256 * 54) 6 opRowBatch030

/-- The row `246` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0246_check : opRowCheckAt 246 opRowSums0246 = true := by
  cega

/-- The stored value of the row `247`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0247 : ℕ := slot (256 * 54) 7 opRowBatch030

/-- The row `247` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0247_check : opRowCheckAt 247 opRowSums0247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
