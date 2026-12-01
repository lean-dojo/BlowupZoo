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
# The rows `104` to `111` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `104` to `111` add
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

* `opRowBatch013`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0104` to `opRowSums0111`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0104_check` to `opRowSums0111_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `104` to `111`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch013 : ℕ :=
  computed_nat% (opRowBatchAt 104 8)

/-- The stored value of the row `104`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0104 : ℕ := slot (256 * 54) 0 opRowBatch013

/-- The row `104` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0104_check : opRowCheckAt 104 opRowSums0104 = true := by
  cega

/-- The stored value of the row `105`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0105 : ℕ := slot (256 * 54) 1 opRowBatch013

/-- The row `105` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0105_check : opRowCheckAt 105 opRowSums0105 = true := by
  cega

/-- The stored value of the row `106`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0106 : ℕ := slot (256 * 54) 2 opRowBatch013

/-- The row `106` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0106_check : opRowCheckAt 106 opRowSums0106 = true := by
  cega

/-- The stored value of the row `107`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0107 : ℕ := slot (256 * 54) 3 opRowBatch013

/-- The row `107` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0107_check : opRowCheckAt 107 opRowSums0107 = true := by
  cega

/-- The stored value of the row `108`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0108 : ℕ := slot (256 * 54) 4 opRowBatch013

/-- The row `108` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0108_check : opRowCheckAt 108 opRowSums0108 = true := by
  cega

/-- The stored value of the row `109`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0109 : ℕ := slot (256 * 54) 5 opRowBatch013

/-- The row `109` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0109_check : opRowCheckAt 109 opRowSums0109 = true := by
  cega

/-- The stored value of the row `110`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0110 : ℕ := slot (256 * 54) 6 opRowBatch013

/-- The row `110` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0110_check : opRowCheckAt 110 opRowSums0110 = true := by
  cega

/-- The stored value of the row `111`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0111 : ℕ := slot (256 * 54) 7 opRowBatch013

/-- The row `111` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0111_check : opRowCheckAt 111 opRowSums0111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
