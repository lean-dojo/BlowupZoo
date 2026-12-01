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
# The rows `360` to `367` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `360` to `367` add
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

* `opRowBatch045`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0360` to `opRowSums0367`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0360_check` to `opRowSums0367_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `360` to `367`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch045 : ℕ :=
  computed_nat% (opRowBatchAt 360 8)

/-- The stored value of the row `360`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0360 : ℕ := slot (256 * 54) 0 opRowBatch045

/-- The row `360` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0360_check : opRowCheckAt 360 opRowSums0360 = true := by
  cega

/-- The stored value of the row `361`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0361 : ℕ := slot (256 * 54) 1 opRowBatch045

/-- The row `361` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0361_check : opRowCheckAt 361 opRowSums0361 = true := by
  cega

/-- The stored value of the row `362`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0362 : ℕ := slot (256 * 54) 2 opRowBatch045

/-- The row `362` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0362_check : opRowCheckAt 362 opRowSums0362 = true := by
  cega

/-- The stored value of the row `363`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0363 : ℕ := slot (256 * 54) 3 opRowBatch045

/-- The row `363` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0363_check : opRowCheckAt 363 opRowSums0363 = true := by
  cega

/-- The stored value of the row `364`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0364 : ℕ := slot (256 * 54) 4 opRowBatch045

/-- The row `364` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0364_check : opRowCheckAt 364 opRowSums0364 = true := by
  cega

/-- The stored value of the row `365`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0365 : ℕ := slot (256 * 54) 5 opRowBatch045

/-- The row `365` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0365_check : opRowCheckAt 365 opRowSums0365 = true := by
  cega

/-- The stored value of the row `366`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0366 : ℕ := slot (256 * 54) 6 opRowBatch045

/-- The row `366` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0366_check : opRowCheckAt 366 opRowSums0366 = true := by
  cega

/-- The stored value of the row `367`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0367 : ℕ := slot (256 * 54) 7 opRowBatch045

/-- The row `367` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0367_check : opRowCheckAt 367 opRowSums0367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
