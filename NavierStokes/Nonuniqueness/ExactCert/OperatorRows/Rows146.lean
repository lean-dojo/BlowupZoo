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
# The rows `1168` to `1175` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1168` to `1175` add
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

* `opRowBatch146`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1168` to `opRowSums1175`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1168_check` to `opRowSums1175_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1168` to `1175`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch146 : ℕ :=
  computed_nat% (opRowBatchAt 1168 8)

/-- The stored value of the row `1168`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1168 : ℕ := slot (256 * 54) 0 opRowBatch146

/-- The row `1168` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1168_check : opRowCheckAt 1168 opRowSums1168 = true := by
  cega

/-- The stored value of the row `1169`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1169 : ℕ := slot (256 * 54) 1 opRowBatch146

/-- The row `1169` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1169_check : opRowCheckAt 1169 opRowSums1169 = true := by
  cega

/-- The stored value of the row `1170`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1170 : ℕ := slot (256 * 54) 2 opRowBatch146

/-- The row `1170` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1170_check : opRowCheckAt 1170 opRowSums1170 = true := by
  cega

/-- The stored value of the row `1171`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1171 : ℕ := slot (256 * 54) 3 opRowBatch146

/-- The row `1171` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1171_check : opRowCheckAt 1171 opRowSums1171 = true := by
  cega

/-- The stored value of the row `1172`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1172 : ℕ := slot (256 * 54) 4 opRowBatch146

/-- The row `1172` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1172_check : opRowCheckAt 1172 opRowSums1172 = true := by
  cega

/-- The stored value of the row `1173`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1173 : ℕ := slot (256 * 54) 5 opRowBatch146

/-- The row `1173` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1173_check : opRowCheckAt 1173 opRowSums1173 = true := by
  cega

/-- The stored value of the row `1174`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1174 : ℕ := slot (256 * 54) 6 opRowBatch146

/-- The row `1174` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1174_check : opRowCheckAt 1174 opRowSums1174 = true := by
  cega

/-- The stored value of the row `1175`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1175 : ℕ := slot (256 * 54) 7 opRowBatch146

/-- The row `1175` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1175_check : opRowCheckAt 1175 opRowSums1175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
