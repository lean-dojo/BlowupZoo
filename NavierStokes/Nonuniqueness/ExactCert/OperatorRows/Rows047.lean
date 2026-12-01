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
# The rows `376` to `383` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `376` to `383` add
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

* `opRowBatch047`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0376` to `opRowSums0383`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0376_check` to `opRowSums0383_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `376` to `383`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch047 : ℕ :=
  computed_nat% (opRowBatchAt 376 8)

/-- The stored value of the row `376`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0376 : ℕ := slot (256 * 54) 0 opRowBatch047

/-- The row `376` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0376_check : opRowCheckAt 376 opRowSums0376 = true := by
  cega

/-- The stored value of the row `377`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0377 : ℕ := slot (256 * 54) 1 opRowBatch047

/-- The row `377` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0377_check : opRowCheckAt 377 opRowSums0377 = true := by
  cega

/-- The stored value of the row `378`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0378 : ℕ := slot (256 * 54) 2 opRowBatch047

/-- The row `378` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0378_check : opRowCheckAt 378 opRowSums0378 = true := by
  cega

/-- The stored value of the row `379`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0379 : ℕ := slot (256 * 54) 3 opRowBatch047

/-- The row `379` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0379_check : opRowCheckAt 379 opRowSums0379 = true := by
  cega

/-- The stored value of the row `380`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0380 : ℕ := slot (256 * 54) 4 opRowBatch047

/-- The row `380` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0380_check : opRowCheckAt 380 opRowSums0380 = true := by
  cega

/-- The stored value of the row `381`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0381 : ℕ := slot (256 * 54) 5 opRowBatch047

/-- The row `381` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0381_check : opRowCheckAt 381 opRowSums0381 = true := by
  cega

/-- The stored value of the row `382`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0382 : ℕ := slot (256 * 54) 6 opRowBatch047

/-- The row `382` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0382_check : opRowCheckAt 382 opRowSums0382 = true := by
  cega

/-- The stored value of the row `383`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0383 : ℕ := slot (256 * 54) 7 opRowBatch047

/-- The row `383` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0383_check : opRowCheckAt 383 opRowSums0383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
