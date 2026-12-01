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
# The rows `192` to `199` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `192` to `199` add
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

* `opRowBatch024`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0192` to `opRowSums0199`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0192_check` to `opRowSums0199_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `192` to `199`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch024 : ℕ :=
  computed_nat% (opRowBatchAt 192 8)

/-- The stored value of the row `192`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0192 : ℕ := slot (256 * 54) 0 opRowBatch024

/-- The row `192` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0192_check : opRowCheckAt 192 opRowSums0192 = true := by
  cega

/-- The stored value of the row `193`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0193 : ℕ := slot (256 * 54) 1 opRowBatch024

/-- The row `193` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0193_check : opRowCheckAt 193 opRowSums0193 = true := by
  cega

/-- The stored value of the row `194`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0194 : ℕ := slot (256 * 54) 2 opRowBatch024

/-- The row `194` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0194_check : opRowCheckAt 194 opRowSums0194 = true := by
  cega

/-- The stored value of the row `195`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0195 : ℕ := slot (256 * 54) 3 opRowBatch024

/-- The row `195` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0195_check : opRowCheckAt 195 opRowSums0195 = true := by
  cega

/-- The stored value of the row `196`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0196 : ℕ := slot (256 * 54) 4 opRowBatch024

/-- The row `196` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0196_check : opRowCheckAt 196 opRowSums0196 = true := by
  cega

/-- The stored value of the row `197`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0197 : ℕ := slot (256 * 54) 5 opRowBatch024

/-- The row `197` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0197_check : opRowCheckAt 197 opRowSums0197 = true := by
  cega

/-- The stored value of the row `198`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0198 : ℕ := slot (256 * 54) 6 opRowBatch024

/-- The row `198` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0198_check : opRowCheckAt 198 opRowSums0198 = true := by
  cega

/-- The stored value of the row `199`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0199 : ℕ := slot (256 * 54) 7 opRowBatch024

/-- The row `199` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0199_check : opRowCheckAt 199 opRowSums0199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
