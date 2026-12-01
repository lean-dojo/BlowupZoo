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
# The rows `64` to `71` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `64` to `71` add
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

* `opRowBatch008`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0064` to `opRowSums0071`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0064_check` to `opRowSums0071_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `64` to `71`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch008 : ℕ :=
  computed_nat% (opRowBatchAt 64 8)

/-- The stored value of the row `64`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0064 : ℕ := slot (256 * 54) 0 opRowBatch008

/-- The row `64` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0064_check : opRowCheckAt 64 opRowSums0064 = true := by
  cega

/-- The stored value of the row `65`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0065 : ℕ := slot (256 * 54) 1 opRowBatch008

/-- The row `65` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0065_check : opRowCheckAt 65 opRowSums0065 = true := by
  cega

/-- The stored value of the row `66`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0066 : ℕ := slot (256 * 54) 2 opRowBatch008

/-- The row `66` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0066_check : opRowCheckAt 66 opRowSums0066 = true := by
  cega

/-- The stored value of the row `67`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0067 : ℕ := slot (256 * 54) 3 opRowBatch008

/-- The row `67` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0067_check : opRowCheckAt 67 opRowSums0067 = true := by
  cega

/-- The stored value of the row `68`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0068 : ℕ := slot (256 * 54) 4 opRowBatch008

/-- The row `68` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0068_check : opRowCheckAt 68 opRowSums0068 = true := by
  cega

/-- The stored value of the row `69`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0069 : ℕ := slot (256 * 54) 5 opRowBatch008

/-- The row `69` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0069_check : opRowCheckAt 69 opRowSums0069 = true := by
  cega

/-- The stored value of the row `70`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0070 : ℕ := slot (256 * 54) 6 opRowBatch008

/-- The row `70` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0070_check : opRowCheckAt 70 opRowSums0070 = true := by
  cega

/-- The stored value of the row `71`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0071 : ℕ := slot (256 * 54) 7 opRowBatch008

/-- The row `71` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0071_check : opRowCheckAt 71 opRowSums0071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
