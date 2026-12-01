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
# The rows `88` to `95` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `88` to `95` add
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

* `opRowBatch011`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0088` to `opRowSums0095`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0088_check` to `opRowSums0095_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `88` to `95`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch011 : ℕ :=
  computed_nat% (opRowBatchAt 88 8)

/-- The stored value of the row `88`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0088 : ℕ := slot (256 * 54) 0 opRowBatch011

/-- The row `88` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0088_check : opRowCheckAt 88 opRowSums0088 = true := by
  cega

/-- The stored value of the row `89`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0089 : ℕ := slot (256 * 54) 1 opRowBatch011

/-- The row `89` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0089_check : opRowCheckAt 89 opRowSums0089 = true := by
  cega

/-- The stored value of the row `90`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0090 : ℕ := slot (256 * 54) 2 opRowBatch011

/-- The row `90` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0090_check : opRowCheckAt 90 opRowSums0090 = true := by
  cega

/-- The stored value of the row `91`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0091 : ℕ := slot (256 * 54) 3 opRowBatch011

/-- The row `91` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0091_check : opRowCheckAt 91 opRowSums0091 = true := by
  cega

/-- The stored value of the row `92`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0092 : ℕ := slot (256 * 54) 4 opRowBatch011

/-- The row `92` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0092_check : opRowCheckAt 92 opRowSums0092 = true := by
  cega

/-- The stored value of the row `93`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0093 : ℕ := slot (256 * 54) 5 opRowBatch011

/-- The row `93` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0093_check : opRowCheckAt 93 opRowSums0093 = true := by
  cega

/-- The stored value of the row `94`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0094 : ℕ := slot (256 * 54) 6 opRowBatch011

/-- The row `94` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0094_check : opRowCheckAt 94 opRowSums0094 = true := by
  cega

/-- The stored value of the row `95`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0095 : ℕ := slot (256 * 54) 7 opRowBatch011

/-- The row `95` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0095_check : opRowCheckAt 95 opRowSums0095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
