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
# The rows `8` to `15` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `8` to `15` add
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

* `opRowBatch001`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0008` to `opRowSums0015`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0008_check` to `opRowSums0015_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `8` to `15`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch001 : ℕ :=
  computed_nat% (opRowBatchAt 8 8)

/-- The stored value of the row `8`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0008 : ℕ := slot (256 * 54) 0 opRowBatch001

/-- The row `8` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0008_check : opRowCheckAt 8 opRowSums0008 = true := by
  cega

/-- The stored value of the row `9`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0009 : ℕ := slot (256 * 54) 1 opRowBatch001

/-- The row `9` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0009_check : opRowCheckAt 9 opRowSums0009 = true := by
  cega

/-- The stored value of the row `10`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0010 : ℕ := slot (256 * 54) 2 opRowBatch001

/-- The row `10` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0010_check : opRowCheckAt 10 opRowSums0010 = true := by
  cega

/-- The stored value of the row `11`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0011 : ℕ := slot (256 * 54) 3 opRowBatch001

/-- The row `11` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0011_check : opRowCheckAt 11 opRowSums0011 = true := by
  cega

/-- The stored value of the row `12`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0012 : ℕ := slot (256 * 54) 4 opRowBatch001

/-- The row `12` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0012_check : opRowCheckAt 12 opRowSums0012 = true := by
  cega

/-- The stored value of the row `13`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0013 : ℕ := slot (256 * 54) 5 opRowBatch001

/-- The row `13` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0013_check : opRowCheckAt 13 opRowSums0013 = true := by
  cega

/-- The stored value of the row `14`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0014 : ℕ := slot (256 * 54) 6 opRowBatch001

/-- The row `14` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0014_check : opRowCheckAt 14 opRowSums0014 = true := by
  cega

/-- The stored value of the row `15`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0015 : ℕ := slot (256 * 54) 7 opRowBatch001

/-- The row `15` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0015_check : opRowCheckAt 15 opRowSums0015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
