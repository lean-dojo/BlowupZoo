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
# The rows `1328` to `1335` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1328` to `1335` add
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

* `opRowBatch166`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1328` to `opRowSums1335`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1328_check` to `opRowSums1335_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1328` to `1335`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch166 : ℕ :=
  computed_nat% (opRowBatchAt 1328 8)

/-- The stored value of the row `1328`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1328 : ℕ := slot (256 * 54) 0 opRowBatch166

/-- The row `1328` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1328_check : opRowCheckAt 1328 opRowSums1328 = true := by
  cega

/-- The stored value of the row `1329`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1329 : ℕ := slot (256 * 54) 1 opRowBatch166

/-- The row `1329` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1329_check : opRowCheckAt 1329 opRowSums1329 = true := by
  cega

/-- The stored value of the row `1330`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1330 : ℕ := slot (256 * 54) 2 opRowBatch166

/-- The row `1330` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1330_check : opRowCheckAt 1330 opRowSums1330 = true := by
  cega

/-- The stored value of the row `1331`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1331 : ℕ := slot (256 * 54) 3 opRowBatch166

/-- The row `1331` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1331_check : opRowCheckAt 1331 opRowSums1331 = true := by
  cega

/-- The stored value of the row `1332`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1332 : ℕ := slot (256 * 54) 4 opRowBatch166

/-- The row `1332` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1332_check : opRowCheckAt 1332 opRowSums1332 = true := by
  cega

/-- The stored value of the row `1333`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1333 : ℕ := slot (256 * 54) 5 opRowBatch166

/-- The row `1333` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1333_check : opRowCheckAt 1333 opRowSums1333 = true := by
  cega

/-- The stored value of the row `1334`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1334 : ℕ := slot (256 * 54) 6 opRowBatch166

/-- The row `1334` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1334_check : opRowCheckAt 1334 opRowSums1334 = true := by
  cega

/-- The stored value of the row `1335`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1335 : ℕ := slot (256 * 54) 7 opRowBatch166

/-- The row `1335` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1335_check : opRowCheckAt 1335 opRowSums1335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
