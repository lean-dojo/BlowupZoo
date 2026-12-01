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
# The rows `960` to `967` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `960` to `967` add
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

* `opRowBatch120`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0960` to `opRowSums0967`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0960_check` to `opRowSums0967_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `960` to `967`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch120 : ℕ :=
  computed_nat% (opRowBatchAt 960 8)

/-- The stored value of the row `960`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0960 : ℕ := slot (256 * 54) 0 opRowBatch120

/-- The row `960` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0960_check : opRowCheckAt 960 opRowSums0960 = true := by
  cega

/-- The stored value of the row `961`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0961 : ℕ := slot (256 * 54) 1 opRowBatch120

/-- The row `961` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0961_check : opRowCheckAt 961 opRowSums0961 = true := by
  cega

/-- The stored value of the row `962`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0962 : ℕ := slot (256 * 54) 2 opRowBatch120

/-- The row `962` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0962_check : opRowCheckAt 962 opRowSums0962 = true := by
  cega

/-- The stored value of the row `963`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0963 : ℕ := slot (256 * 54) 3 opRowBatch120

/-- The row `963` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0963_check : opRowCheckAt 963 opRowSums0963 = true := by
  cega

/-- The stored value of the row `964`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0964 : ℕ := slot (256 * 54) 4 opRowBatch120

/-- The row `964` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0964_check : opRowCheckAt 964 opRowSums0964 = true := by
  cega

/-- The stored value of the row `965`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0965 : ℕ := slot (256 * 54) 5 opRowBatch120

/-- The row `965` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0965_check : opRowCheckAt 965 opRowSums0965 = true := by
  cega

/-- The stored value of the row `966`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0966 : ℕ := slot (256 * 54) 6 opRowBatch120

/-- The row `966` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0966_check : opRowCheckAt 966 opRowSums0966 = true := by
  cega

/-- The stored value of the row `967`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0967 : ℕ := slot (256 * 54) 7 opRowBatch120

/-- The row `967` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0967_check : opRowCheckAt 967 opRowSums0967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
