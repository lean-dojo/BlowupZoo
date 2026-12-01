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
# The rows `328` to `335` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `328` to `335` add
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

* `opRowBatch041`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0328` to `opRowSums0335`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0328_check` to `opRowSums0335_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `328` to `335`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch041 : ℕ :=
  computed_nat% (opRowBatchAt 328 8)

/-- The stored value of the row `328`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0328 : ℕ := slot (256 * 54) 0 opRowBatch041

/-- The row `328` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0328_check : opRowCheckAt 328 opRowSums0328 = true := by
  cega

/-- The stored value of the row `329`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0329 : ℕ := slot (256 * 54) 1 opRowBatch041

/-- The row `329` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0329_check : opRowCheckAt 329 opRowSums0329 = true := by
  cega

/-- The stored value of the row `330`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0330 : ℕ := slot (256 * 54) 2 opRowBatch041

/-- The row `330` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0330_check : opRowCheckAt 330 opRowSums0330 = true := by
  cega

/-- The stored value of the row `331`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0331 : ℕ := slot (256 * 54) 3 opRowBatch041

/-- The row `331` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0331_check : opRowCheckAt 331 opRowSums0331 = true := by
  cega

/-- The stored value of the row `332`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0332 : ℕ := slot (256 * 54) 4 opRowBatch041

/-- The row `332` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0332_check : opRowCheckAt 332 opRowSums0332 = true := by
  cega

/-- The stored value of the row `333`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0333 : ℕ := slot (256 * 54) 5 opRowBatch041

/-- The row `333` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0333_check : opRowCheckAt 333 opRowSums0333 = true := by
  cega

/-- The stored value of the row `334`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0334 : ℕ := slot (256 * 54) 6 opRowBatch041

/-- The row `334` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0334_check : opRowCheckAt 334 opRowSums0334 = true := by
  cega

/-- The stored value of the row `335`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0335 : ℕ := slot (256 * 54) 7 opRowBatch041

/-- The row `335` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0335_check : opRowCheckAt 335 opRowSums0335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
