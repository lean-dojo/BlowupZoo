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
# The rows `1200` to `1207` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1200` to `1207` add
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

* `opRowBatch150`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1200` to `opRowSums1207`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1200_check` to `opRowSums1207_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1200` to `1207`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch150 : ℕ :=
  computed_nat% (opRowBatchAt 1200 8)

/-- The stored value of the row `1200`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1200 : ℕ := slot (256 * 54) 0 opRowBatch150

/-- The row `1200` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1200_check : opRowCheckAt 1200 opRowSums1200 = true := by
  cega

/-- The stored value of the row `1201`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1201 : ℕ := slot (256 * 54) 1 opRowBatch150

/-- The row `1201` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1201_check : opRowCheckAt 1201 opRowSums1201 = true := by
  cega

/-- The stored value of the row `1202`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1202 : ℕ := slot (256 * 54) 2 opRowBatch150

/-- The row `1202` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1202_check : opRowCheckAt 1202 opRowSums1202 = true := by
  cega

/-- The stored value of the row `1203`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1203 : ℕ := slot (256 * 54) 3 opRowBatch150

/-- The row `1203` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1203_check : opRowCheckAt 1203 opRowSums1203 = true := by
  cega

/-- The stored value of the row `1204`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1204 : ℕ := slot (256 * 54) 4 opRowBatch150

/-- The row `1204` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1204_check : opRowCheckAt 1204 opRowSums1204 = true := by
  cega

/-- The stored value of the row `1205`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1205 : ℕ := slot (256 * 54) 5 opRowBatch150

/-- The row `1205` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1205_check : opRowCheckAt 1205 opRowSums1205 = true := by
  cega

/-- The stored value of the row `1206`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1206 : ℕ := slot (256 * 54) 6 opRowBatch150

/-- The row `1206` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1206_check : opRowCheckAt 1206 opRowSums1206 = true := by
  cega

/-- The stored value of the row `1207`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1207 : ℕ := slot (256 * 54) 7 opRowBatch150

/-- The row `1207` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1207_check : opRowCheckAt 1207 opRowSums1207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
