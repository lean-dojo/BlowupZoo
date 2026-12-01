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
# The rows `16` to `23` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `16` to `23` add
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

* `opRowBatch002`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0016` to `opRowSums0023`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0016_check` to `opRowSums0023_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `16` to `23`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch002 : ℕ :=
  computed_nat% (opRowBatchAt 16 8)

/-- The stored value of the row `16`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0016 : ℕ := slot (256 * 54) 0 opRowBatch002

/-- The row `16` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0016_check : opRowCheckAt 16 opRowSums0016 = true := by
  cega

/-- The stored value of the row `17`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0017 : ℕ := slot (256 * 54) 1 opRowBatch002

/-- The row `17` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0017_check : opRowCheckAt 17 opRowSums0017 = true := by
  cega

/-- The stored value of the row `18`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0018 : ℕ := slot (256 * 54) 2 opRowBatch002

/-- The row `18` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0018_check : opRowCheckAt 18 opRowSums0018 = true := by
  cega

/-- The stored value of the row `19`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0019 : ℕ := slot (256 * 54) 3 opRowBatch002

/-- The row `19` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0019_check : opRowCheckAt 19 opRowSums0019 = true := by
  cega

/-- The stored value of the row `20`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0020 : ℕ := slot (256 * 54) 4 opRowBatch002

/-- The row `20` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0020_check : opRowCheckAt 20 opRowSums0020 = true := by
  cega

/-- The stored value of the row `21`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0021 : ℕ := slot (256 * 54) 5 opRowBatch002

/-- The row `21` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0021_check : opRowCheckAt 21 opRowSums0021 = true := by
  cega

/-- The stored value of the row `22`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0022 : ℕ := slot (256 * 54) 6 opRowBatch002

/-- The row `22` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0022_check : opRowCheckAt 22 opRowSums0022 = true := by
  cega

/-- The stored value of the row `23`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0023 : ℕ := slot (256 * 54) 7 opRowBatch002

/-- The row `23` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0023_check : opRowCheckAt 23 opRowSums0023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
