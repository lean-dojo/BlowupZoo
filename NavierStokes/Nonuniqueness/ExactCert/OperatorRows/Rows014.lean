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
# The rows `112` to `119` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `112` to `119` add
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

* `opRowBatch014`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0112` to `opRowSums0119`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0112_check` to `opRowSums0119_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `112` to `119`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch014 : ℕ :=
  computed_nat% (opRowBatchAt 112 8)

/-- The stored value of the row `112`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0112 : ℕ := slot (256 * 54) 0 opRowBatch014

/-- The row `112` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0112_check : opRowCheckAt 112 opRowSums0112 = true := by
  cega

/-- The stored value of the row `113`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0113 : ℕ := slot (256 * 54) 1 opRowBatch014

/-- The row `113` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0113_check : opRowCheckAt 113 opRowSums0113 = true := by
  cega

/-- The stored value of the row `114`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0114 : ℕ := slot (256 * 54) 2 opRowBatch014

/-- The row `114` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0114_check : opRowCheckAt 114 opRowSums0114 = true := by
  cega

/-- The stored value of the row `115`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0115 : ℕ := slot (256 * 54) 3 opRowBatch014

/-- The row `115` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0115_check : opRowCheckAt 115 opRowSums0115 = true := by
  cega

/-- The stored value of the row `116`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0116 : ℕ := slot (256 * 54) 4 opRowBatch014

/-- The row `116` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0116_check : opRowCheckAt 116 opRowSums0116 = true := by
  cega

/-- The stored value of the row `117`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0117 : ℕ := slot (256 * 54) 5 opRowBatch014

/-- The row `117` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0117_check : opRowCheckAt 117 opRowSums0117 = true := by
  cega

/-- The stored value of the row `118`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0118 : ℕ := slot (256 * 54) 6 opRowBatch014

/-- The row `118` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0118_check : opRowCheckAt 118 opRowSums0118 = true := by
  cega

/-- The stored value of the row `119`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0119 : ℕ := slot (256 * 54) 7 opRowBatch014

/-- The row `119` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0119_check : opRowCheckAt 119 opRowSums0119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
