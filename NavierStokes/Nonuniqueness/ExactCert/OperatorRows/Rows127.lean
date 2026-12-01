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
# The rows `1016` to `1023` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `1016` to `1023` add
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

* `opRowBatch127`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums1016` to `opRowSums1023`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums1016_check` to `opRowSums1023_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `1016` to `1023`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch127 : ℕ :=
  computed_nat% (opRowBatchAt 1016 8)

/-- The stored value of the row `1016`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1016 : ℕ := slot (256 * 54) 0 opRowBatch127

/-- The row `1016` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1016_check : opRowCheckAt 1016 opRowSums1016 = true := by
  cega

/-- The stored value of the row `1017`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1017 : ℕ := slot (256 * 54) 1 opRowBatch127

/-- The row `1017` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1017_check : opRowCheckAt 1017 opRowSums1017 = true := by
  cega

/-- The stored value of the row `1018`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1018 : ℕ := slot (256 * 54) 2 opRowBatch127

/-- The row `1018` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1018_check : opRowCheckAt 1018 opRowSums1018 = true := by
  cega

/-- The stored value of the row `1019`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1019 : ℕ := slot (256 * 54) 3 opRowBatch127

/-- The row `1019` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1019_check : opRowCheckAt 1019 opRowSums1019 = true := by
  cega

/-- The stored value of the row `1020`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1020 : ℕ := slot (256 * 54) 4 opRowBatch127

/-- The row `1020` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1020_check : opRowCheckAt 1020 opRowSums1020 = true := by
  cega

/-- The stored value of the row `1021`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1021 : ℕ := slot (256 * 54) 5 opRowBatch127

/-- The row `1021` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1021_check : opRowCheckAt 1021 opRowSums1021 = true := by
  cega

/-- The stored value of the row `1022`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1022 : ℕ := slot (256 * 54) 6 opRowBatch127

/-- The row `1022` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1022_check : opRowCheckAt 1022 opRowSums1022 = true := by
  cega

/-- The stored value of the row `1023`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums1023 : ℕ := slot (256 * 54) 7 opRowBatch127

/-- The row `1023` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums1023_check : opRowCheckAt 1023 opRowSums1023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
