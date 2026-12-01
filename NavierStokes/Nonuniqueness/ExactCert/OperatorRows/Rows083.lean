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
# The rows `664` to `671` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `664` to `671` add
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

* `opRowBatch083`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0664` to `opRowSums0671`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0664_check` to `opRowSums0671_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `664` to `671`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch083 : ℕ :=
  computed_nat% (opRowBatchAt 664 8)

/-- The stored value of the row `664`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0664 : ℕ := slot (256 * 54) 0 opRowBatch083

/-- The row `664` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0664_check : opRowCheckAt 664 opRowSums0664 = true := by
  cega

/-- The stored value of the row `665`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0665 : ℕ := slot (256 * 54) 1 opRowBatch083

/-- The row `665` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0665_check : opRowCheckAt 665 opRowSums0665 = true := by
  cega

/-- The stored value of the row `666`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0666 : ℕ := slot (256 * 54) 2 opRowBatch083

/-- The row `666` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0666_check : opRowCheckAt 666 opRowSums0666 = true := by
  cega

/-- The stored value of the row `667`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0667 : ℕ := slot (256 * 54) 3 opRowBatch083

/-- The row `667` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0667_check : opRowCheckAt 667 opRowSums0667 = true := by
  cega

/-- The stored value of the row `668`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0668 : ℕ := slot (256 * 54) 4 opRowBatch083

/-- The row `668` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0668_check : opRowCheckAt 668 opRowSums0668 = true := by
  cega

/-- The stored value of the row `669`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0669 : ℕ := slot (256 * 54) 5 opRowBatch083

/-- The row `669` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0669_check : opRowCheckAt 669 opRowSums0669 = true := by
  cega

/-- The stored value of the row `670`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0670 : ℕ := slot (256 * 54) 6 opRowBatch083

/-- The row `670` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0670_check : opRowCheckAt 670 opRowSums0670 = true := by
  cega

/-- The stored value of the row `671`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0671 : ℕ := slot (256 * 54) 7 opRowBatch083

/-- The row `671` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0671_check : opRowCheckAt 671 opRowSums0671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
