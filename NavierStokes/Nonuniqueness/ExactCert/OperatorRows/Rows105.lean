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
# The rows `840` to `847` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `840` to `847` add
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

* `opRowBatch105`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0840` to `opRowSums0847`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0840_check` to `opRowSums0847_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `840` to `847`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch105 : ℕ :=
  computed_nat% (opRowBatchAt 840 8)

/-- The stored value of the row `840`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0840 : ℕ := slot (256 * 54) 0 opRowBatch105

/-- The row `840` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0840_check : opRowCheckAt 840 opRowSums0840 = true := by
  cega

/-- The stored value of the row `841`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0841 : ℕ := slot (256 * 54) 1 opRowBatch105

/-- The row `841` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0841_check : opRowCheckAt 841 opRowSums0841 = true := by
  cega

/-- The stored value of the row `842`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0842 : ℕ := slot (256 * 54) 2 opRowBatch105

/-- The row `842` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0842_check : opRowCheckAt 842 opRowSums0842 = true := by
  cega

/-- The stored value of the row `843`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0843 : ℕ := slot (256 * 54) 3 opRowBatch105

/-- The row `843` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0843_check : opRowCheckAt 843 opRowSums0843 = true := by
  cega

/-- The stored value of the row `844`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0844 : ℕ := slot (256 * 54) 4 opRowBatch105

/-- The row `844` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0844_check : opRowCheckAt 844 opRowSums0844 = true := by
  cega

/-- The stored value of the row `845`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0845 : ℕ := slot (256 * 54) 5 opRowBatch105

/-- The row `845` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0845_check : opRowCheckAt 845 opRowSums0845 = true := by
  cega

/-- The stored value of the row `846`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0846 : ℕ := slot (256 * 54) 6 opRowBatch105

/-- The row `846` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0846_check : opRowCheckAt 846 opRowSums0846 = true := by
  cega

/-- The stored value of the row `847`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0847 : ℕ := slot (256 * 54) 7 opRowBatch105

/-- The row `847` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0847_check : opRowCheckAt 847 opRowSums0847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
