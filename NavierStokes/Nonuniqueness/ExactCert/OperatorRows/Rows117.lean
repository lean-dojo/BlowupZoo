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
# The rows `936` to `943` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `936` to `943` add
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

* `opRowBatch117`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0936` to `opRowSums0943`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0936_check` to `opRowSums0943_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `936` to `943`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch117 : ℕ :=
  computed_nat% (opRowBatchAt 936 8)

/-- The stored value of the row `936`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0936 : ℕ := slot (256 * 54) 0 opRowBatch117

/-- The row `936` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0936_check : opRowCheckAt 936 opRowSums0936 = true := by
  cega

/-- The stored value of the row `937`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0937 : ℕ := slot (256 * 54) 1 opRowBatch117

/-- The row `937` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0937_check : opRowCheckAt 937 opRowSums0937 = true := by
  cega

/-- The stored value of the row `938`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0938 : ℕ := slot (256 * 54) 2 opRowBatch117

/-- The row `938` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0938_check : opRowCheckAt 938 opRowSums0938 = true := by
  cega

/-- The stored value of the row `939`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0939 : ℕ := slot (256 * 54) 3 opRowBatch117

/-- The row `939` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0939_check : opRowCheckAt 939 opRowSums0939 = true := by
  cega

/-- The stored value of the row `940`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0940 : ℕ := slot (256 * 54) 4 opRowBatch117

/-- The row `940` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0940_check : opRowCheckAt 940 opRowSums0940 = true := by
  cega

/-- The stored value of the row `941`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0941 : ℕ := slot (256 * 54) 5 opRowBatch117

/-- The row `941` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0941_check : opRowCheckAt 941 opRowSums0941 = true := by
  cega

/-- The stored value of the row `942`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0942 : ℕ := slot (256 * 54) 6 opRowBatch117

/-- The row `942` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0942_check : opRowCheckAt 942 opRowSums0942 = true := by
  cega

/-- The stored value of the row `943`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0943 : ℕ := slot (256 * 54) 7 opRowBatch117

/-- The row `943` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0943_check : opRowCheckAt 943 opRowSums0943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
