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
# The rows `896` to `903` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `896` to `903` add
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

* `opRowBatch112`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0896` to `opRowSums0903`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0896_check` to `opRowSums0903_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `896` to `903`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch112 : ℕ :=
  computed_nat% (opRowBatchAt 896 8)

/-- The stored value of the row `896`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0896 : ℕ := slot (256 * 54) 0 opRowBatch112

/-- The row `896` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0896_check : opRowCheckAt 896 opRowSums0896 = true := by
  cega

/-- The stored value of the row `897`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0897 : ℕ := slot (256 * 54) 1 opRowBatch112

/-- The row `897` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0897_check : opRowCheckAt 897 opRowSums0897 = true := by
  cega

/-- The stored value of the row `898`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0898 : ℕ := slot (256 * 54) 2 opRowBatch112

/-- The row `898` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0898_check : opRowCheckAt 898 opRowSums0898 = true := by
  cega

/-- The stored value of the row `899`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0899 : ℕ := slot (256 * 54) 3 opRowBatch112

/-- The row `899` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0899_check : opRowCheckAt 899 opRowSums0899 = true := by
  cega

/-- The stored value of the row `900`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0900 : ℕ := slot (256 * 54) 4 opRowBatch112

/-- The row `900` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0900_check : opRowCheckAt 900 opRowSums0900 = true := by
  cega

/-- The stored value of the row `901`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0901 : ℕ := slot (256 * 54) 5 opRowBatch112

/-- The row `901` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0901_check : opRowCheckAt 901 opRowSums0901 = true := by
  cega

/-- The stored value of the row `902`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0902 : ℕ := slot (256 * 54) 6 opRowBatch112

/-- The row `902` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0902_check : opRowCheckAt 902 opRowSums0902 = true := by
  cega

/-- The stored value of the row `903`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0903 : ℕ := slot (256 * 54) 7 opRowBatch112

/-- The row `903` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0903_check : opRowCheckAt 903 opRowSums0903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
