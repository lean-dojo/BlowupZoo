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
# The rows `456` to `463` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `456` to `463` add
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

* `opRowBatch057`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0456` to `opRowSums0463`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0456_check` to `opRowSums0463_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `456` to `463`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch057 : ℕ :=
  computed_nat% (opRowBatchAt 456 8)

/-- The stored value of the row `456`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0456 : ℕ := slot (256 * 54) 0 opRowBatch057

/-- The row `456` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0456_check : opRowCheckAt 456 opRowSums0456 = true := by
  cega

/-- The stored value of the row `457`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0457 : ℕ := slot (256 * 54) 1 opRowBatch057

/-- The row `457` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0457_check : opRowCheckAt 457 opRowSums0457 = true := by
  cega

/-- The stored value of the row `458`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0458 : ℕ := slot (256 * 54) 2 opRowBatch057

/-- The row `458` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0458_check : opRowCheckAt 458 opRowSums0458 = true := by
  cega

/-- The stored value of the row `459`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0459 : ℕ := slot (256 * 54) 3 opRowBatch057

/-- The row `459` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0459_check : opRowCheckAt 459 opRowSums0459 = true := by
  cega

/-- The stored value of the row `460`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0460 : ℕ := slot (256 * 54) 4 opRowBatch057

/-- The row `460` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0460_check : opRowCheckAt 460 opRowSums0460 = true := by
  cega

/-- The stored value of the row `461`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0461 : ℕ := slot (256 * 54) 5 opRowBatch057

/-- The row `461` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0461_check : opRowCheckAt 461 opRowSums0461 = true := by
  cega

/-- The stored value of the row `462`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0462 : ℕ := slot (256 * 54) 6 opRowBatch057

/-- The row `462` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0462_check : opRowCheckAt 462 opRowSums0462 = true := by
  cega

/-- The stored value of the row `463`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0463 : ℕ := slot (256 * 54) 7 opRowBatch057

/-- The row `463` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0463_check : opRowCheckAt 463 opRowSums0463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
