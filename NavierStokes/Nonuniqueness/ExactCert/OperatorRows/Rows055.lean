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
# The rows `440` to `447` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `440` to `447` add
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

* `opRowBatch055`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0440` to `opRowSums0447`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0440_check` to `opRowSums0447_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `440` to `447`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch055 : ℕ :=
  computed_nat% (opRowBatchAt 440 8)

/-- The stored value of the row `440`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0440 : ℕ := slot (256 * 54) 0 opRowBatch055

/-- The row `440` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0440_check : opRowCheckAt 440 opRowSums0440 = true := by
  cega

/-- The stored value of the row `441`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0441 : ℕ := slot (256 * 54) 1 opRowBatch055

/-- The row `441` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0441_check : opRowCheckAt 441 opRowSums0441 = true := by
  cega

/-- The stored value of the row `442`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0442 : ℕ := slot (256 * 54) 2 opRowBatch055

/-- The row `442` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0442_check : opRowCheckAt 442 opRowSums0442 = true := by
  cega

/-- The stored value of the row `443`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0443 : ℕ := slot (256 * 54) 3 opRowBatch055

/-- The row `443` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0443_check : opRowCheckAt 443 opRowSums0443 = true := by
  cega

/-- The stored value of the row `444`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0444 : ℕ := slot (256 * 54) 4 opRowBatch055

/-- The row `444` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0444_check : opRowCheckAt 444 opRowSums0444 = true := by
  cega

/-- The stored value of the row `445`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0445 : ℕ := slot (256 * 54) 5 opRowBatch055

/-- The row `445` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0445_check : opRowCheckAt 445 opRowSums0445 = true := by
  cega

/-- The stored value of the row `446`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0446 : ℕ := slot (256 * 54) 6 opRowBatch055

/-- The row `446` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0446_check : opRowCheckAt 446 opRowSums0446 = true := by
  cega

/-- The stored value of the row `447`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0447 : ℕ := slot (256 * 54) 7 opRowBatch055

/-- The row `447` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0447_check : opRowCheckAt 447 opRowSums0447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
