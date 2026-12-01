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
# The rows `200` to `207` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `200` to `207` add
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

* `opRowBatch025`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0200` to `opRowSums0207`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0200_check` to `opRowSums0207_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `200` to `207`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch025 : ℕ :=
  computed_nat% (opRowBatchAt 200 8)

/-- The stored value of the row `200`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0200 : ℕ := slot (256 * 54) 0 opRowBatch025

/-- The row `200` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0200_check : opRowCheckAt 200 opRowSums0200 = true := by
  cega

/-- The stored value of the row `201`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0201 : ℕ := slot (256 * 54) 1 opRowBatch025

/-- The row `201` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0201_check : opRowCheckAt 201 opRowSums0201 = true := by
  cega

/-- The stored value of the row `202`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0202 : ℕ := slot (256 * 54) 2 opRowBatch025

/-- The row `202` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0202_check : opRowCheckAt 202 opRowSums0202 = true := by
  cega

/-- The stored value of the row `203`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0203 : ℕ := slot (256 * 54) 3 opRowBatch025

/-- The row `203` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0203_check : opRowCheckAt 203 opRowSums0203 = true := by
  cega

/-- The stored value of the row `204`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0204 : ℕ := slot (256 * 54) 4 opRowBatch025

/-- The row `204` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0204_check : opRowCheckAt 204 opRowSums0204 = true := by
  cega

/-- The stored value of the row `205`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0205 : ℕ := slot (256 * 54) 5 opRowBatch025

/-- The row `205` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0205_check : opRowCheckAt 205 opRowSums0205 = true := by
  cega

/-- The stored value of the row `206`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0206 : ℕ := slot (256 * 54) 6 opRowBatch025

/-- The row `206` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0206_check : opRowCheckAt 206 opRowSums0206 = true := by
  cega

/-- The stored value of the row `207`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0207 : ℕ := slot (256 * 54) 7 opRowBatch025

/-- The row `207` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0207_check : opRowCheckAt 207 opRowSums0207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
