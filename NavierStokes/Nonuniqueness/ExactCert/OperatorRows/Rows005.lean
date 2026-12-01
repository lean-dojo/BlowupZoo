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
# The rows `40` to `47` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `40` to `47` add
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

* `opRowBatch005`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0040` to `opRowSums0047`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0040_check` to `opRowSums0047_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `40` to `47`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch005 : ℕ :=
  computed_nat% (opRowBatchAt 40 8)

/-- The stored value of the row `40`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0040 : ℕ := slot (256 * 54) 0 opRowBatch005

/-- The row `40` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0040_check : opRowCheckAt 40 opRowSums0040 = true := by
  cega

/-- The stored value of the row `41`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0041 : ℕ := slot (256 * 54) 1 opRowBatch005

/-- The row `41` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0041_check : opRowCheckAt 41 opRowSums0041 = true := by
  cega

/-- The stored value of the row `42`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0042 : ℕ := slot (256 * 54) 2 opRowBatch005

/-- The row `42` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0042_check : opRowCheckAt 42 opRowSums0042 = true := by
  cega

/-- The stored value of the row `43`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0043 : ℕ := slot (256 * 54) 3 opRowBatch005

/-- The row `43` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0043_check : opRowCheckAt 43 opRowSums0043 = true := by
  cega

/-- The stored value of the row `44`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0044 : ℕ := slot (256 * 54) 4 opRowBatch005

/-- The row `44` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0044_check : opRowCheckAt 44 opRowSums0044 = true := by
  cega

/-- The stored value of the row `45`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0045 : ℕ := slot (256 * 54) 5 opRowBatch005

/-- The row `45` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0045_check : opRowCheckAt 45 opRowSums0045 = true := by
  cega

/-- The stored value of the row `46`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0046 : ℕ := slot (256 * 54) 6 opRowBatch005

/-- The row `46` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0046_check : opRowCheckAt 46 opRowSums0046 = true := by
  cega

/-- The stored value of the row `47`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0047 : ℕ := slot (256 * 54) 7 opRowBatch005

/-- The row `47` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0047_check : opRowCheckAt 47 opRowSums0047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
