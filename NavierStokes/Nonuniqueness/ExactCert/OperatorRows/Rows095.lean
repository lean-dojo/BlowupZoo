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
# The rows `760` to `767` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `760` to `767` add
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

* `opRowBatch095`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0760` to `opRowSums0767`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0760_check` to `opRowSums0767_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `760` to `767`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch095 : ℕ :=
  computed_nat% (opRowBatchAt 760 8)

/-- The stored value of the row `760`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0760 : ℕ := slot (256 * 54) 0 opRowBatch095

/-- The row `760` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0760_check : opRowCheckAt 760 opRowSums0760 = true := by
  cega

/-- The stored value of the row `761`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0761 : ℕ := slot (256 * 54) 1 opRowBatch095

/-- The row `761` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0761_check : opRowCheckAt 761 opRowSums0761 = true := by
  cega

/-- The stored value of the row `762`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0762 : ℕ := slot (256 * 54) 2 opRowBatch095

/-- The row `762` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0762_check : opRowCheckAt 762 opRowSums0762 = true := by
  cega

/-- The stored value of the row `763`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0763 : ℕ := slot (256 * 54) 3 opRowBatch095

/-- The row `763` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0763_check : opRowCheckAt 763 opRowSums0763 = true := by
  cega

/-- The stored value of the row `764`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0764 : ℕ := slot (256 * 54) 4 opRowBatch095

/-- The row `764` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0764_check : opRowCheckAt 764 opRowSums0764 = true := by
  cega

/-- The stored value of the row `765`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0765 : ℕ := slot (256 * 54) 5 opRowBatch095

/-- The row `765` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0765_check : opRowCheckAt 765 opRowSums0765 = true := by
  cega

/-- The stored value of the row `766`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0766 : ℕ := slot (256 * 54) 6 opRowBatch095

/-- The row `766` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0766_check : opRowCheckAt 766 opRowSums0766 = true := by
  cega

/-- The stored value of the row `767`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0767 : ℕ := slot (256 * 54) 7 opRowBatch095

/-- The row `767` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0767_check : opRowCheckAt 767 opRowSums0767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
