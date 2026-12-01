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
# The rows `624` to `631` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `624` to `631` add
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

* `opRowBatch078`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0624` to `opRowSums0631`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0624_check` to `opRowSums0631_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `624` to `631`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch078 : ℕ :=
  computed_nat% (opRowBatchAt 624 8)

/-- The stored value of the row `624`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0624 : ℕ := slot (256 * 54) 0 opRowBatch078

/-- The row `624` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0624_check : opRowCheckAt 624 opRowSums0624 = true := by
  cega

/-- The stored value of the row `625`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0625 : ℕ := slot (256 * 54) 1 opRowBatch078

/-- The row `625` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0625_check : opRowCheckAt 625 opRowSums0625 = true := by
  cega

/-- The stored value of the row `626`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0626 : ℕ := slot (256 * 54) 2 opRowBatch078

/-- The row `626` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0626_check : opRowCheckAt 626 opRowSums0626 = true := by
  cega

/-- The stored value of the row `627`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0627 : ℕ := slot (256 * 54) 3 opRowBatch078

/-- The row `627` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0627_check : opRowCheckAt 627 opRowSums0627 = true := by
  cega

/-- The stored value of the row `628`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0628 : ℕ := slot (256 * 54) 4 opRowBatch078

/-- The row `628` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0628_check : opRowCheckAt 628 opRowSums0628 = true := by
  cega

/-- The stored value of the row `629`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0629 : ℕ := slot (256 * 54) 5 opRowBatch078

/-- The row `629` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0629_check : opRowCheckAt 629 opRowSums0629 = true := by
  cega

/-- The stored value of the row `630`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0630 : ℕ := slot (256 * 54) 6 opRowBatch078

/-- The row `630` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0630_check : opRowCheckAt 630 opRowSums0630 = true := by
  cega

/-- The stored value of the row `631`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0631 : ℕ := slot (256 * 54) 7 opRowBatch078

/-- The row `631` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0631_check : opRowCheckAt 631 opRowSums0631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
