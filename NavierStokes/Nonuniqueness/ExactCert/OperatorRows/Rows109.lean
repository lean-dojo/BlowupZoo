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
# The rows `872` to `879` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `872` to `879` add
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

* `opRowBatch109`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0872` to `opRowSums0879`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0872_check` to `opRowSums0879_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `872` to `879`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch109 : ℕ :=
  computed_nat% (opRowBatchAt 872 8)

/-- The stored value of the row `872`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0872 : ℕ := slot (256 * 54) 0 opRowBatch109

/-- The row `872` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0872_check : opRowCheckAt 872 opRowSums0872 = true := by
  cega

/-- The stored value of the row `873`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0873 : ℕ := slot (256 * 54) 1 opRowBatch109

/-- The row `873` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0873_check : opRowCheckAt 873 opRowSums0873 = true := by
  cega

/-- The stored value of the row `874`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0874 : ℕ := slot (256 * 54) 2 opRowBatch109

/-- The row `874` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0874_check : opRowCheckAt 874 opRowSums0874 = true := by
  cega

/-- The stored value of the row `875`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0875 : ℕ := slot (256 * 54) 3 opRowBatch109

/-- The row `875` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0875_check : opRowCheckAt 875 opRowSums0875 = true := by
  cega

/-- The stored value of the row `876`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0876 : ℕ := slot (256 * 54) 4 opRowBatch109

/-- The row `876` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0876_check : opRowCheckAt 876 opRowSums0876 = true := by
  cega

/-- The stored value of the row `877`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0877 : ℕ := slot (256 * 54) 5 opRowBatch109

/-- The row `877` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0877_check : opRowCheckAt 877 opRowSums0877 = true := by
  cega

/-- The stored value of the row `878`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0878 : ℕ := slot (256 * 54) 6 opRowBatch109

/-- The row `878` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0878_check : opRowCheckAt 878 opRowSums0878 = true := by
  cega

/-- The stored value of the row `879`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0879 : ℕ := slot (256 * 54) 7 opRowBatch109

/-- The row `879` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0879_check : opRowCheckAt 879 opRowSums0879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
