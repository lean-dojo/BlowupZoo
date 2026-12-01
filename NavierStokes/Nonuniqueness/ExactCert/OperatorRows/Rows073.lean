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
# The rows `584` to `591` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `584` to `591` add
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

* `opRowBatch073`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0584` to `opRowSums0591`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0584_check` to `opRowSums0591_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `584` to `591`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch073 : ℕ :=
  computed_nat% (opRowBatchAt 584 8)

/-- The stored value of the row `584`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0584 : ℕ := slot (256 * 54) 0 opRowBatch073

/-- The row `584` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0584_check : opRowCheckAt 584 opRowSums0584 = true := by
  cega

/-- The stored value of the row `585`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0585 : ℕ := slot (256 * 54) 1 opRowBatch073

/-- The row `585` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0585_check : opRowCheckAt 585 opRowSums0585 = true := by
  cega

/-- The stored value of the row `586`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0586 : ℕ := slot (256 * 54) 2 opRowBatch073

/-- The row `586` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0586_check : opRowCheckAt 586 opRowSums0586 = true := by
  cega

/-- The stored value of the row `587`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0587 : ℕ := slot (256 * 54) 3 opRowBatch073

/-- The row `587` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0587_check : opRowCheckAt 587 opRowSums0587 = true := by
  cega

/-- The stored value of the row `588`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0588 : ℕ := slot (256 * 54) 4 opRowBatch073

/-- The row `588` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0588_check : opRowCheckAt 588 opRowSums0588 = true := by
  cega

/-- The stored value of the row `589`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0589 : ℕ := slot (256 * 54) 5 opRowBatch073

/-- The row `589` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0589_check : opRowCheckAt 589 opRowSums0589 = true := by
  cega

/-- The stored value of the row `590`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0590 : ℕ := slot (256 * 54) 6 opRowBatch073

/-- The row `590` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0590_check : opRowCheckAt 590 opRowSums0590 = true := by
  cega

/-- The stored value of the row `591`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0591 : ℕ := slot (256 * 54) 7 opRowBatch073

/-- The row `591` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0591_check : opRowCheckAt 591 opRowSums0591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
