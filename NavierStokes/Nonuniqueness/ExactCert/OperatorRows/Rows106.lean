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
# The rows `848` to `855` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `848` to `855` add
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

* `opRowBatch106`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0848` to `opRowSums0855`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0848_check` to `opRowSums0855_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `848` to `855`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch106 : ℕ :=
  computed_nat% (opRowBatchAt 848 8)

/-- The stored value of the row `848`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0848 : ℕ := slot (256 * 54) 0 opRowBatch106

/-- The row `848` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0848_check : opRowCheckAt 848 opRowSums0848 = true := by
  cega

/-- The stored value of the row `849`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0849 : ℕ := slot (256 * 54) 1 opRowBatch106

/-- The row `849` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0849_check : opRowCheckAt 849 opRowSums0849 = true := by
  cega

/-- The stored value of the row `850`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0850 : ℕ := slot (256 * 54) 2 opRowBatch106

/-- The row `850` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0850_check : opRowCheckAt 850 opRowSums0850 = true := by
  cega

/-- The stored value of the row `851`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0851 : ℕ := slot (256 * 54) 3 opRowBatch106

/-- The row `851` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0851_check : opRowCheckAt 851 opRowSums0851 = true := by
  cega

/-- The stored value of the row `852`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0852 : ℕ := slot (256 * 54) 4 opRowBatch106

/-- The row `852` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0852_check : opRowCheckAt 852 opRowSums0852 = true := by
  cega

/-- The stored value of the row `853`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0853 : ℕ := slot (256 * 54) 5 opRowBatch106

/-- The row `853` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0853_check : opRowCheckAt 853 opRowSums0853 = true := by
  cega

/-- The stored value of the row `854`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0854 : ℕ := slot (256 * 54) 6 opRowBatch106

/-- The row `854` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0854_check : opRowCheckAt 854 opRowSums0854 = true := by
  cega

/-- The stored value of the row `855`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0855 : ℕ := slot (256 * 54) 7 opRowBatch106

/-- The row `855` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0855_check : opRowCheckAt 855 opRowSums0855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
