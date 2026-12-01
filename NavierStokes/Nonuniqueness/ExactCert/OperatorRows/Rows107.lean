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
# The rows `856` to `863` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `856` to `863` add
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

* `opRowBatch107`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0856` to `opRowSums0863`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0856_check` to `opRowSums0863_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `856` to `863`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch107 : ℕ :=
  computed_nat% (opRowBatchAt 856 8)

/-- The stored value of the row `856`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0856 : ℕ := slot (256 * 54) 0 opRowBatch107

/-- The row `856` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0856_check : opRowCheckAt 856 opRowSums0856 = true := by
  cega

/-- The stored value of the row `857`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0857 : ℕ := slot (256 * 54) 1 opRowBatch107

/-- The row `857` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0857_check : opRowCheckAt 857 opRowSums0857 = true := by
  cega

/-- The stored value of the row `858`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0858 : ℕ := slot (256 * 54) 2 opRowBatch107

/-- The row `858` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0858_check : opRowCheckAt 858 opRowSums0858 = true := by
  cega

/-- The stored value of the row `859`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0859 : ℕ := slot (256 * 54) 3 opRowBatch107

/-- The row `859` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0859_check : opRowCheckAt 859 opRowSums0859 = true := by
  cega

/-- The stored value of the row `860`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0860 : ℕ := slot (256 * 54) 4 opRowBatch107

/-- The row `860` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0860_check : opRowCheckAt 860 opRowSums0860 = true := by
  cega

/-- The stored value of the row `861`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0861 : ℕ := slot (256 * 54) 5 opRowBatch107

/-- The row `861` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0861_check : opRowCheckAt 861 opRowSums0861 = true := by
  cega

/-- The stored value of the row `862`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0862 : ℕ := slot (256 * 54) 6 opRowBatch107

/-- The row `862` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0862_check : opRowCheckAt 862 opRowSums0862 = true := by
  cega

/-- The stored value of the row `863`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0863 : ℕ := slot (256 * 54) 7 opRowBatch107

/-- The row `863` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0863_check : opRowCheckAt 863 opRowSums0863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
