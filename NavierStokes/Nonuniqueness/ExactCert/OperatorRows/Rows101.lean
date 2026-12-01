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
# The rows `808` to `815` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `808` to `815` add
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

* `opRowBatch101`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0808` to `opRowSums0815`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0808_check` to `opRowSums0815_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `808` to `815`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch101 : ℕ :=
  computed_nat% (opRowBatchAt 808 8)

/-- The stored value of the row `808`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0808 : ℕ := slot (256 * 54) 0 opRowBatch101

/-- The row `808` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0808_check : opRowCheckAt 808 opRowSums0808 = true := by
  cega

/-- The stored value of the row `809`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0809 : ℕ := slot (256 * 54) 1 opRowBatch101

/-- The row `809` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0809_check : opRowCheckAt 809 opRowSums0809 = true := by
  cega

/-- The stored value of the row `810`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0810 : ℕ := slot (256 * 54) 2 opRowBatch101

/-- The row `810` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0810_check : opRowCheckAt 810 opRowSums0810 = true := by
  cega

/-- The stored value of the row `811`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0811 : ℕ := slot (256 * 54) 3 opRowBatch101

/-- The row `811` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0811_check : opRowCheckAt 811 opRowSums0811 = true := by
  cega

/-- The stored value of the row `812`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0812 : ℕ := slot (256 * 54) 4 opRowBatch101

/-- The row `812` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0812_check : opRowCheckAt 812 opRowSums0812 = true := by
  cega

/-- The stored value of the row `813`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0813 : ℕ := slot (256 * 54) 5 opRowBatch101

/-- The row `813` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0813_check : opRowCheckAt 813 opRowSums0813 = true := by
  cega

/-- The stored value of the row `814`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0814 : ℕ := slot (256 * 54) 6 opRowBatch101

/-- The row `814` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0814_check : opRowCheckAt 814 opRowSums0814 = true := by
  cega

/-- The stored value of the row `815`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0815 : ℕ := slot (256 * 54) 7 opRowBatch101

/-- The row `815` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0815_check : opRowCheckAt 815 opRowSums0815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
