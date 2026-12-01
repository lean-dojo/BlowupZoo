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
# The rows `880` to `887` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `880` to `887` add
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

* `opRowBatch110`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0880` to `opRowSums0887`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0880_check` to `opRowSums0887_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `880` to `887`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch110 : ℕ :=
  computed_nat% (opRowBatchAt 880 8)

/-- The stored value of the row `880`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0880 : ℕ := slot (256 * 54) 0 opRowBatch110

/-- The row `880` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0880_check : opRowCheckAt 880 opRowSums0880 = true := by
  cega

/-- The stored value of the row `881`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0881 : ℕ := slot (256 * 54) 1 opRowBatch110

/-- The row `881` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0881_check : opRowCheckAt 881 opRowSums0881 = true := by
  cega

/-- The stored value of the row `882`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0882 : ℕ := slot (256 * 54) 2 opRowBatch110

/-- The row `882` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0882_check : opRowCheckAt 882 opRowSums0882 = true := by
  cega

/-- The stored value of the row `883`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0883 : ℕ := slot (256 * 54) 3 opRowBatch110

/-- The row `883` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0883_check : opRowCheckAt 883 opRowSums0883 = true := by
  cega

/-- The stored value of the row `884`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0884 : ℕ := slot (256 * 54) 4 opRowBatch110

/-- The row `884` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0884_check : opRowCheckAt 884 opRowSums0884 = true := by
  cega

/-- The stored value of the row `885`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0885 : ℕ := slot (256 * 54) 5 opRowBatch110

/-- The row `885` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0885_check : opRowCheckAt 885 opRowSums0885 = true := by
  cega

/-- The stored value of the row `886`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0886 : ℕ := slot (256 * 54) 6 opRowBatch110

/-- The row `886` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0886_check : opRowCheckAt 886 opRowSums0886 = true := by
  cega

/-- The stored value of the row `887`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0887 : ℕ := slot (256 * 54) 7 opRowBatch110

/-- The row `887` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0887_check : opRowCheckAt 887 opRowSums0887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
