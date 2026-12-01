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
# The rows `160` to `167` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `160` to `167` add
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

* `opRowBatch020`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0160` to `opRowSums0167`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0160_check` to `opRowSums0167_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `160` to `167`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch020 : ℕ :=
  computed_nat% (opRowBatchAt 160 8)

/-- The stored value of the row `160`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0160 : ℕ := slot (256 * 54) 0 opRowBatch020

/-- The row `160` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0160_check : opRowCheckAt 160 opRowSums0160 = true := by
  cega

/-- The stored value of the row `161`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0161 : ℕ := slot (256 * 54) 1 opRowBatch020

/-- The row `161` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0161_check : opRowCheckAt 161 opRowSums0161 = true := by
  cega

/-- The stored value of the row `162`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0162 : ℕ := slot (256 * 54) 2 opRowBatch020

/-- The row `162` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0162_check : opRowCheckAt 162 opRowSums0162 = true := by
  cega

/-- The stored value of the row `163`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0163 : ℕ := slot (256 * 54) 3 opRowBatch020

/-- The row `163` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0163_check : opRowCheckAt 163 opRowSums0163 = true := by
  cega

/-- The stored value of the row `164`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0164 : ℕ := slot (256 * 54) 4 opRowBatch020

/-- The row `164` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0164_check : opRowCheckAt 164 opRowSums0164 = true := by
  cega

/-- The stored value of the row `165`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0165 : ℕ := slot (256 * 54) 5 opRowBatch020

/-- The row `165` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0165_check : opRowCheckAt 165 opRowSums0165 = true := by
  cega

/-- The stored value of the row `166`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0166 : ℕ := slot (256 * 54) 6 opRowBatch020

/-- The row `166` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0166_check : opRowCheckAt 166 opRowSums0166 = true := by
  cega

/-- The stored value of the row `167`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0167 : ℕ := slot (256 * 54) 7 opRowBatch020

/-- The row `167` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0167_check : opRowCheckAt 167 opRowSums0167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
