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
# The rows `928` to `935` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `928` to `935` add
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

* `opRowBatch116`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0928` to `opRowSums0935`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0928_check` to `opRowSums0935_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `928` to `935`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch116 : ℕ :=
  computed_nat% (opRowBatchAt 928 8)

/-- The stored value of the row `928`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0928 : ℕ := slot (256 * 54) 0 opRowBatch116

/-- The row `928` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0928_check : opRowCheckAt 928 opRowSums0928 = true := by
  cega

/-- The stored value of the row `929`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0929 : ℕ := slot (256 * 54) 1 opRowBatch116

/-- The row `929` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0929_check : opRowCheckAt 929 opRowSums0929 = true := by
  cega

/-- The stored value of the row `930`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0930 : ℕ := slot (256 * 54) 2 opRowBatch116

/-- The row `930` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0930_check : opRowCheckAt 930 opRowSums0930 = true := by
  cega

/-- The stored value of the row `931`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0931 : ℕ := slot (256 * 54) 3 opRowBatch116

/-- The row `931` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0931_check : opRowCheckAt 931 opRowSums0931 = true := by
  cega

/-- The stored value of the row `932`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0932 : ℕ := slot (256 * 54) 4 opRowBatch116

/-- The row `932` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0932_check : opRowCheckAt 932 opRowSums0932 = true := by
  cega

/-- The stored value of the row `933`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0933 : ℕ := slot (256 * 54) 5 opRowBatch116

/-- The row `933` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0933_check : opRowCheckAt 933 opRowSums0933 = true := by
  cega

/-- The stored value of the row `934`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0934 : ℕ := slot (256 * 54) 6 opRowBatch116

/-- The row `934` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0934_check : opRowCheckAt 934 opRowSums0934 = true := by
  cega

/-- The stored value of the row `935`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0935 : ℕ := slot (256 * 54) 7 opRowBatch116

/-- The row `935` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0935_check : opRowCheckAt 935 opRowSums0935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
