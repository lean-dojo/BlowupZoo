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
# The rows `952` to `959` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `952` to `959` add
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

* `opRowBatch119`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0952` to `opRowSums0959`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0952_check` to `opRowSums0959_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `952` to `959`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch119 : ℕ :=
  computed_nat% (opRowBatchAt 952 8)

/-- The stored value of the row `952`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0952 : ℕ := slot (256 * 54) 0 opRowBatch119

/-- The row `952` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0952_check : opRowCheckAt 952 opRowSums0952 = true := by
  cega

/-- The stored value of the row `953`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0953 : ℕ := slot (256 * 54) 1 opRowBatch119

/-- The row `953` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0953_check : opRowCheckAt 953 opRowSums0953 = true := by
  cega

/-- The stored value of the row `954`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0954 : ℕ := slot (256 * 54) 2 opRowBatch119

/-- The row `954` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0954_check : opRowCheckAt 954 opRowSums0954 = true := by
  cega

/-- The stored value of the row `955`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0955 : ℕ := slot (256 * 54) 3 opRowBatch119

/-- The row `955` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0955_check : opRowCheckAt 955 opRowSums0955 = true := by
  cega

/-- The stored value of the row `956`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0956 : ℕ := slot (256 * 54) 4 opRowBatch119

/-- The row `956` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0956_check : opRowCheckAt 956 opRowSums0956 = true := by
  cega

/-- The stored value of the row `957`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0957 : ℕ := slot (256 * 54) 5 opRowBatch119

/-- The row `957` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0957_check : opRowCheckAt 957 opRowSums0957 = true := by
  cega

/-- The stored value of the row `958`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0958 : ℕ := slot (256 * 54) 6 opRowBatch119

/-- The row `958` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0958_check : opRowCheckAt 958 opRowSums0958 = true := by
  cega

/-- The stored value of the row `959`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0959 : ℕ := slot (256 * 54) 7 opRowBatch119

/-- The row `959` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0959_check : opRowCheckAt 959 opRowSums0959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
