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
# The rows `632` to `639` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `632` to `639` add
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

* `opRowBatch079`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0632` to `opRowSums0639`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0632_check` to `opRowSums0639_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `632` to `639`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch079 : ℕ :=
  computed_nat% (opRowBatchAt 632 8)

/-- The stored value of the row `632`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0632 : ℕ := slot (256 * 54) 0 opRowBatch079

/-- The row `632` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0632_check : opRowCheckAt 632 opRowSums0632 = true := by
  cega

/-- The stored value of the row `633`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0633 : ℕ := slot (256 * 54) 1 opRowBatch079

/-- The row `633` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0633_check : opRowCheckAt 633 opRowSums0633 = true := by
  cega

/-- The stored value of the row `634`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0634 : ℕ := slot (256 * 54) 2 opRowBatch079

/-- The row `634` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0634_check : opRowCheckAt 634 opRowSums0634 = true := by
  cega

/-- The stored value of the row `635`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0635 : ℕ := slot (256 * 54) 3 opRowBatch079

/-- The row `635` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0635_check : opRowCheckAt 635 opRowSums0635 = true := by
  cega

/-- The stored value of the row `636`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0636 : ℕ := slot (256 * 54) 4 opRowBatch079

/-- The row `636` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0636_check : opRowCheckAt 636 opRowSums0636 = true := by
  cega

/-- The stored value of the row `637`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0637 : ℕ := slot (256 * 54) 5 opRowBatch079

/-- The row `637` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0637_check : opRowCheckAt 637 opRowSums0637 = true := by
  cega

/-- The stored value of the row `638`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0638 : ℕ := slot (256 * 54) 6 opRowBatch079

/-- The row `638` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0638_check : opRowCheckAt 638 opRowSums0638 = true := by
  cega

/-- The stored value of the row `639`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0639 : ℕ := slot (256 * 54) 7 opRowBatch079

/-- The row `639` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0639_check : opRowCheckAt 639 opRowSums0639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
