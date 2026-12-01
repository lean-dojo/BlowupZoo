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
# The rows `984` to `991` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `984` to `991` add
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

* `opRowBatch123`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0984` to `opRowSums0991`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0984_check` to `opRowSums0991_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `984` to `991`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch123 : ℕ :=
  computed_nat% (opRowBatchAt 984 8)

/-- The stored value of the row `984`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0984 : ℕ := slot (256 * 54) 0 opRowBatch123

/-- The row `984` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0984_check : opRowCheckAt 984 opRowSums0984 = true := by
  cega

/-- The stored value of the row `985`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0985 : ℕ := slot (256 * 54) 1 opRowBatch123

/-- The row `985` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0985_check : opRowCheckAt 985 opRowSums0985 = true := by
  cega

/-- The stored value of the row `986`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0986 : ℕ := slot (256 * 54) 2 opRowBatch123

/-- The row `986` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0986_check : opRowCheckAt 986 opRowSums0986 = true := by
  cega

/-- The stored value of the row `987`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0987 : ℕ := slot (256 * 54) 3 opRowBatch123

/-- The row `987` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0987_check : opRowCheckAt 987 opRowSums0987 = true := by
  cega

/-- The stored value of the row `988`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0988 : ℕ := slot (256 * 54) 4 opRowBatch123

/-- The row `988` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0988_check : opRowCheckAt 988 opRowSums0988 = true := by
  cega

/-- The stored value of the row `989`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0989 : ℕ := slot (256 * 54) 5 opRowBatch123

/-- The row `989` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0989_check : opRowCheckAt 989 opRowSums0989 = true := by
  cega

/-- The stored value of the row `990`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0990 : ℕ := slot (256 * 54) 6 opRowBatch123

/-- The row `990` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0990_check : opRowCheckAt 990 opRowSums0990 = true := by
  cega

/-- The stored value of the row `991`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0991 : ℕ := slot (256 * 54) 7 opRowBatch123

/-- The row `991` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0991_check : opRowCheckAt 991 opRowSums0991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
