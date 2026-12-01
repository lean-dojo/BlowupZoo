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
# The rows `184` to `191` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `184` to `191` add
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

* `opRowBatch023`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0184` to `opRowSums0191`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0184_check` to `opRowSums0191_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `184` to `191`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch023 : ℕ :=
  computed_nat% (opRowBatchAt 184 8)

/-- The stored value of the row `184`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0184 : ℕ := slot (256 * 54) 0 opRowBatch023

/-- The row `184` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0184_check : opRowCheckAt 184 opRowSums0184 = true := by
  cega

/-- The stored value of the row `185`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0185 : ℕ := slot (256 * 54) 1 opRowBatch023

/-- The row `185` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0185_check : opRowCheckAt 185 opRowSums0185 = true := by
  cega

/-- The stored value of the row `186`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0186 : ℕ := slot (256 * 54) 2 opRowBatch023

/-- The row `186` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0186_check : opRowCheckAt 186 opRowSums0186 = true := by
  cega

/-- The stored value of the row `187`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0187 : ℕ := slot (256 * 54) 3 opRowBatch023

/-- The row `187` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0187_check : opRowCheckAt 187 opRowSums0187 = true := by
  cega

/-- The stored value of the row `188`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0188 : ℕ := slot (256 * 54) 4 opRowBatch023

/-- The row `188` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0188_check : opRowCheckAt 188 opRowSums0188 = true := by
  cega

/-- The stored value of the row `189`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0189 : ℕ := slot (256 * 54) 5 opRowBatch023

/-- The row `189` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0189_check : opRowCheckAt 189 opRowSums0189 = true := by
  cega

/-- The stored value of the row `190`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0190 : ℕ := slot (256 * 54) 6 opRowBatch023

/-- The row `190` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0190_check : opRowCheckAt 190 opRowSums0190 = true := by
  cega

/-- The stored value of the row `191`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0191 : ℕ := slot (256 * 54) 7 opRowBatch023

/-- The row `191` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0191_check : opRowCheckAt 191 opRowSums0191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
