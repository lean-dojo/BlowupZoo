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
# The rows `232` to `239` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `232` to `239` add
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

* `opRowBatch029`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0232` to `opRowSums0239`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0232_check` to `opRowSums0239_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `232` to `239`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch029 : ℕ :=
  computed_nat% (opRowBatchAt 232 8)

/-- The stored value of the row `232`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0232 : ℕ := slot (256 * 54) 0 opRowBatch029

/-- The row `232` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0232_check : opRowCheckAt 232 opRowSums0232 = true := by
  cega

/-- The stored value of the row `233`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0233 : ℕ := slot (256 * 54) 1 opRowBatch029

/-- The row `233` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0233_check : opRowCheckAt 233 opRowSums0233 = true := by
  cega

/-- The stored value of the row `234`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0234 : ℕ := slot (256 * 54) 2 opRowBatch029

/-- The row `234` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0234_check : opRowCheckAt 234 opRowSums0234 = true := by
  cega

/-- The stored value of the row `235`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0235 : ℕ := slot (256 * 54) 3 opRowBatch029

/-- The row `235` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0235_check : opRowCheckAt 235 opRowSums0235 = true := by
  cega

/-- The stored value of the row `236`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0236 : ℕ := slot (256 * 54) 4 opRowBatch029

/-- The row `236` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0236_check : opRowCheckAt 236 opRowSums0236 = true := by
  cega

/-- The stored value of the row `237`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0237 : ℕ := slot (256 * 54) 5 opRowBatch029

/-- The row `237` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0237_check : opRowCheckAt 237 opRowSums0237 = true := by
  cega

/-- The stored value of the row `238`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0238 : ℕ := slot (256 * 54) 6 opRowBatch029

/-- The row `238` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0238_check : opRowCheckAt 238 opRowSums0238 = true := by
  cega

/-- The stored value of the row `239`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0239 : ℕ := slot (256 * 54) 7 opRowBatch029

/-- The row `239` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0239_check : opRowCheckAt 239 opRowSums0239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
