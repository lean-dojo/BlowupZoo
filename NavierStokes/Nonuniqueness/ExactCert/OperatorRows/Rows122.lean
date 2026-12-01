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
# The rows `976` to `983` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `976` to `983` add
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

* `opRowBatch122`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0976` to `opRowSums0983`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0976_check` to `opRowSums0983_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `976` to `983`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch122 : ℕ :=
  computed_nat% (opRowBatchAt 976 8)

/-- The stored value of the row `976`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0976 : ℕ := slot (256 * 54) 0 opRowBatch122

/-- The row `976` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0976_check : opRowCheckAt 976 opRowSums0976 = true := by
  cega

/-- The stored value of the row `977`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0977 : ℕ := slot (256 * 54) 1 opRowBatch122

/-- The row `977` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0977_check : opRowCheckAt 977 opRowSums0977 = true := by
  cega

/-- The stored value of the row `978`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0978 : ℕ := slot (256 * 54) 2 opRowBatch122

/-- The row `978` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0978_check : opRowCheckAt 978 opRowSums0978 = true := by
  cega

/-- The stored value of the row `979`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0979 : ℕ := slot (256 * 54) 3 opRowBatch122

/-- The row `979` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0979_check : opRowCheckAt 979 opRowSums0979 = true := by
  cega

/-- The stored value of the row `980`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0980 : ℕ := slot (256 * 54) 4 opRowBatch122

/-- The row `980` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0980_check : opRowCheckAt 980 opRowSums0980 = true := by
  cega

/-- The stored value of the row `981`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0981 : ℕ := slot (256 * 54) 5 opRowBatch122

/-- The row `981` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0981_check : opRowCheckAt 981 opRowSums0981 = true := by
  cega

/-- The stored value of the row `982`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0982 : ℕ := slot (256 * 54) 6 opRowBatch122

/-- The row `982` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0982_check : opRowCheckAt 982 opRowSums0982 = true := by
  cega

/-- The stored value of the row `983`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0983 : ℕ := slot (256 * 54) 7 opRowBatch122

/-- The row `983` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0983_check : opRowCheckAt 983 opRowSums0983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
