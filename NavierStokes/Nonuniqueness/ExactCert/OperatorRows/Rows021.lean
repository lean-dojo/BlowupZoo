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
# The rows `168` to `175` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `168` to `175` add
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

* `opRowBatch021`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0168` to `opRowSums0175`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0168_check` to `opRowSums0175_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `168` to `175`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch021 : ℕ :=
  computed_nat% (opRowBatchAt 168 8)

/-- The stored value of the row `168`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0168 : ℕ := slot (256 * 54) 0 opRowBatch021

/-- The row `168` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0168_check : opRowCheckAt 168 opRowSums0168 = true := by
  cega

/-- The stored value of the row `169`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0169 : ℕ := slot (256 * 54) 1 opRowBatch021

/-- The row `169` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0169_check : opRowCheckAt 169 opRowSums0169 = true := by
  cega

/-- The stored value of the row `170`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0170 : ℕ := slot (256 * 54) 2 opRowBatch021

/-- The row `170` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0170_check : opRowCheckAt 170 opRowSums0170 = true := by
  cega

/-- The stored value of the row `171`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0171 : ℕ := slot (256 * 54) 3 opRowBatch021

/-- The row `171` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0171_check : opRowCheckAt 171 opRowSums0171 = true := by
  cega

/-- The stored value of the row `172`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0172 : ℕ := slot (256 * 54) 4 opRowBatch021

/-- The row `172` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0172_check : opRowCheckAt 172 opRowSums0172 = true := by
  cega

/-- The stored value of the row `173`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0173 : ℕ := slot (256 * 54) 5 opRowBatch021

/-- The row `173` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0173_check : opRowCheckAt 173 opRowSums0173 = true := by
  cega

/-- The stored value of the row `174`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0174 : ℕ := slot (256 * 54) 6 opRowBatch021

/-- The row `174` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0174_check : opRowCheckAt 174 opRowSums0174 = true := by
  cega

/-- The stored value of the row `175`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0175 : ℕ := slot (256 * 54) 7 opRowBatch021

/-- The row `175` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0175_check : opRowCheckAt 175 opRowSums0175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
