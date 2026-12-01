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
# The rows `768` to `775` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `768` to `775` add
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

* `opRowBatch096`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0768` to `opRowSums0775`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0768_check` to `opRowSums0775_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `768` to `775`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch096 : ℕ :=
  computed_nat% (opRowBatchAt 768 8)

/-- The stored value of the row `768`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0768 : ℕ := slot (256 * 54) 0 opRowBatch096

/-- The row `768` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0768_check : opRowCheckAt 768 opRowSums0768 = true := by
  cega

/-- The stored value of the row `769`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0769 : ℕ := slot (256 * 54) 1 opRowBatch096

/-- The row `769` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0769_check : opRowCheckAt 769 opRowSums0769 = true := by
  cega

/-- The stored value of the row `770`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0770 : ℕ := slot (256 * 54) 2 opRowBatch096

/-- The row `770` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0770_check : opRowCheckAt 770 opRowSums0770 = true := by
  cega

/-- The stored value of the row `771`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0771 : ℕ := slot (256 * 54) 3 opRowBatch096

/-- The row `771` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0771_check : opRowCheckAt 771 opRowSums0771 = true := by
  cega

/-- The stored value of the row `772`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0772 : ℕ := slot (256 * 54) 4 opRowBatch096

/-- The row `772` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0772_check : opRowCheckAt 772 opRowSums0772 = true := by
  cega

/-- The stored value of the row `773`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0773 : ℕ := slot (256 * 54) 5 opRowBatch096

/-- The row `773` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0773_check : opRowCheckAt 773 opRowSums0773 = true := by
  cega

/-- The stored value of the row `774`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0774 : ℕ := slot (256 * 54) 6 opRowBatch096

/-- The row `774` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0774_check : opRowCheckAt 774 opRowSums0774 = true := by
  cega

/-- The stored value of the row `775`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0775 : ℕ := slot (256 * 54) 7 opRowBatch096

/-- The row `775` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0775_check : opRowCheckAt 775 opRowSums0775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
