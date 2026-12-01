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
# The rows `296` to `303` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `296` to `303` add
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

* `opRowBatch037`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0296` to `opRowSums0303`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0296_check` to `opRowSums0303_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `296` to `303`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch037 : ℕ :=
  computed_nat% (opRowBatchAt 296 8)

/-- The stored value of the row `296`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0296 : ℕ := slot (256 * 54) 0 opRowBatch037

/-- The row `296` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0296_check : opRowCheckAt 296 opRowSums0296 = true := by
  cega

/-- The stored value of the row `297`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0297 : ℕ := slot (256 * 54) 1 opRowBatch037

/-- The row `297` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0297_check : opRowCheckAt 297 opRowSums0297 = true := by
  cega

/-- The stored value of the row `298`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0298 : ℕ := slot (256 * 54) 2 opRowBatch037

/-- The row `298` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0298_check : opRowCheckAt 298 opRowSums0298 = true := by
  cega

/-- The stored value of the row `299`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0299 : ℕ := slot (256 * 54) 3 opRowBatch037

/-- The row `299` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0299_check : opRowCheckAt 299 opRowSums0299 = true := by
  cega

/-- The stored value of the row `300`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0300 : ℕ := slot (256 * 54) 4 opRowBatch037

/-- The row `300` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0300_check : opRowCheckAt 300 opRowSums0300 = true := by
  cega

/-- The stored value of the row `301`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0301 : ℕ := slot (256 * 54) 5 opRowBatch037

/-- The row `301` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0301_check : opRowCheckAt 301 opRowSums0301 = true := by
  cega

/-- The stored value of the row `302`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0302 : ℕ := slot (256 * 54) 6 opRowBatch037

/-- The row `302` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0302_check : opRowCheckAt 302 opRowSums0302 = true := by
  cega

/-- The stored value of the row `303`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0303 : ℕ := slot (256 * 54) 7 opRowBatch037

/-- The row `303` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0303_check : opRowCheckAt 303 opRowSums0303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
