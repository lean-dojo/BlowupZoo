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
# The rows `832` to `839` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `832` to `839` add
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

* `opRowBatch104`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0832` to `opRowSums0839`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0832_check` to `opRowSums0839_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `832` to `839`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch104 : ℕ :=
  computed_nat% (opRowBatchAt 832 8)

/-- The stored value of the row `832`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0832 : ℕ := slot (256 * 54) 0 opRowBatch104

/-- The row `832` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0832_check : opRowCheckAt 832 opRowSums0832 = true := by
  cega

/-- The stored value of the row `833`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0833 : ℕ := slot (256 * 54) 1 opRowBatch104

/-- The row `833` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0833_check : opRowCheckAt 833 opRowSums0833 = true := by
  cega

/-- The stored value of the row `834`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0834 : ℕ := slot (256 * 54) 2 opRowBatch104

/-- The row `834` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0834_check : opRowCheckAt 834 opRowSums0834 = true := by
  cega

/-- The stored value of the row `835`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0835 : ℕ := slot (256 * 54) 3 opRowBatch104

/-- The row `835` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0835_check : opRowCheckAt 835 opRowSums0835 = true := by
  cega

/-- The stored value of the row `836`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0836 : ℕ := slot (256 * 54) 4 opRowBatch104

/-- The row `836` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0836_check : opRowCheckAt 836 opRowSums0836 = true := by
  cega

/-- The stored value of the row `837`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0837 : ℕ := slot (256 * 54) 5 opRowBatch104

/-- The row `837` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0837_check : opRowCheckAt 837 opRowSums0837 = true := by
  cega

/-- The stored value of the row `838`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0838 : ℕ := slot (256 * 54) 6 opRowBatch104

/-- The row `838` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0838_check : opRowCheckAt 838 opRowSums0838 = true := by
  cega

/-- The stored value of the row `839`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0839 : ℕ := slot (256 * 54) 7 opRowBatch104

/-- The row `839` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0839_check : opRowCheckAt 839 opRowSums0839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
