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
# The rows `784` to `791` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `784` to `791` add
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

* `opRowBatch098`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0784` to `opRowSums0791`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0784_check` to `opRowSums0791_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `784` to `791`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch098 : ℕ :=
  computed_nat% (opRowBatchAt 784 8)

/-- The stored value of the row `784`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0784 : ℕ := slot (256 * 54) 0 opRowBatch098

/-- The row `784` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0784_check : opRowCheckAt 784 opRowSums0784 = true := by
  cega

/-- The stored value of the row `785`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0785 : ℕ := slot (256 * 54) 1 opRowBatch098

/-- The row `785` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0785_check : opRowCheckAt 785 opRowSums0785 = true := by
  cega

/-- The stored value of the row `786`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0786 : ℕ := slot (256 * 54) 2 opRowBatch098

/-- The row `786` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0786_check : opRowCheckAt 786 opRowSums0786 = true := by
  cega

/-- The stored value of the row `787`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0787 : ℕ := slot (256 * 54) 3 opRowBatch098

/-- The row `787` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0787_check : opRowCheckAt 787 opRowSums0787 = true := by
  cega

/-- The stored value of the row `788`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0788 : ℕ := slot (256 * 54) 4 opRowBatch098

/-- The row `788` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0788_check : opRowCheckAt 788 opRowSums0788 = true := by
  cega

/-- The stored value of the row `789`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0789 : ℕ := slot (256 * 54) 5 opRowBatch098

/-- The row `789` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0789_check : opRowCheckAt 789 opRowSums0789 = true := by
  cega

/-- The stored value of the row `790`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0790 : ℕ := slot (256 * 54) 6 opRowBatch098

/-- The row `790` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0790_check : opRowCheckAt 790 opRowSums0790 = true := by
  cega

/-- The stored value of the row `791`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0791 : ℕ := slot (256 * 54) 7 opRowBatch098

/-- The row `791` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0791_check : opRowCheckAt 791 opRowSums0791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
