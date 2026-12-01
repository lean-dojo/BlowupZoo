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
# The rows `256` to `263` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `256` to `263` add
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

* `opRowBatch032`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0256` to `opRowSums0263`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0256_check` to `opRowSums0263_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `256` to `263`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch032 : ℕ :=
  computed_nat% (opRowBatchAt 256 8)

/-- The stored value of the row `256`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0256 : ℕ := slot (256 * 54) 0 opRowBatch032

/-- The row `256` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0256_check : opRowCheckAt 256 opRowSums0256 = true := by
  cega

/-- The stored value of the row `257`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0257 : ℕ := slot (256 * 54) 1 opRowBatch032

/-- The row `257` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0257_check : opRowCheckAt 257 opRowSums0257 = true := by
  cega

/-- The stored value of the row `258`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0258 : ℕ := slot (256 * 54) 2 opRowBatch032

/-- The row `258` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0258_check : opRowCheckAt 258 opRowSums0258 = true := by
  cega

/-- The stored value of the row `259`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0259 : ℕ := slot (256 * 54) 3 opRowBatch032

/-- The row `259` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0259_check : opRowCheckAt 259 opRowSums0259 = true := by
  cega

/-- The stored value of the row `260`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0260 : ℕ := slot (256 * 54) 4 opRowBatch032

/-- The row `260` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0260_check : opRowCheckAt 260 opRowSums0260 = true := by
  cega

/-- The stored value of the row `261`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0261 : ℕ := slot (256 * 54) 5 opRowBatch032

/-- The row `261` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0261_check : opRowCheckAt 261 opRowSums0261 = true := by
  cega

/-- The stored value of the row `262`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0262 : ℕ := slot (256 * 54) 6 opRowBatch032

/-- The row `262` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0262_check : opRowCheckAt 262 opRowSums0262 = true := by
  cega

/-- The stored value of the row `263`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0263 : ℕ := slot (256 * 54) 7 opRowBatch032

/-- The row `263` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0263_check : opRowCheckAt 263 opRowSums0263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
