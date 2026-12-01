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
# The rows `560` to `567` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `560` to `567` add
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

* `opRowBatch070`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0560` to `opRowSums0567`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0560_check` to `opRowSums0567_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `560` to `567`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch070 : ℕ :=
  computed_nat% (opRowBatchAt 560 8)

/-- The stored value of the row `560`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0560 : ℕ := slot (256 * 54) 0 opRowBatch070

/-- The row `560` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0560_check : opRowCheckAt 560 opRowSums0560 = true := by
  cega

/-- The stored value of the row `561`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0561 : ℕ := slot (256 * 54) 1 opRowBatch070

/-- The row `561` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0561_check : opRowCheckAt 561 opRowSums0561 = true := by
  cega

/-- The stored value of the row `562`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0562 : ℕ := slot (256 * 54) 2 opRowBatch070

/-- The row `562` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0562_check : opRowCheckAt 562 opRowSums0562 = true := by
  cega

/-- The stored value of the row `563`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0563 : ℕ := slot (256 * 54) 3 opRowBatch070

/-- The row `563` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0563_check : opRowCheckAt 563 opRowSums0563 = true := by
  cega

/-- The stored value of the row `564`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0564 : ℕ := slot (256 * 54) 4 opRowBatch070

/-- The row `564` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0564_check : opRowCheckAt 564 opRowSums0564 = true := by
  cega

/-- The stored value of the row `565`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0565 : ℕ := slot (256 * 54) 5 opRowBatch070

/-- The row `565` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0565_check : opRowCheckAt 565 opRowSums0565 = true := by
  cega

/-- The stored value of the row `566`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0566 : ℕ := slot (256 * 54) 6 opRowBatch070

/-- The row `566` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0566_check : opRowCheckAt 566 opRowSums0566 = true := by
  cega

/-- The stored value of the row `567`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0567 : ℕ := slot (256 * 54) 7 opRowBatch070

/-- The row `567` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0567_check : opRowCheckAt 567 opRowSums0567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
