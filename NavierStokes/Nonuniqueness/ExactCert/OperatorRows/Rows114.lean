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
# The rows `912` to `919` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `912` to `919` add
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

* `opRowBatch114`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0912` to `opRowSums0919`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0912_check` to `opRowSums0919_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `912` to `919`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch114 : ℕ :=
  computed_nat% (opRowBatchAt 912 8)

/-- The stored value of the row `912`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0912 : ℕ := slot (256 * 54) 0 opRowBatch114

/-- The row `912` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0912_check : opRowCheckAt 912 opRowSums0912 = true := by
  cega

/-- The stored value of the row `913`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0913 : ℕ := slot (256 * 54) 1 opRowBatch114

/-- The row `913` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0913_check : opRowCheckAt 913 opRowSums0913 = true := by
  cega

/-- The stored value of the row `914`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0914 : ℕ := slot (256 * 54) 2 opRowBatch114

/-- The row `914` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0914_check : opRowCheckAt 914 opRowSums0914 = true := by
  cega

/-- The stored value of the row `915`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0915 : ℕ := slot (256 * 54) 3 opRowBatch114

/-- The row `915` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0915_check : opRowCheckAt 915 opRowSums0915 = true := by
  cega

/-- The stored value of the row `916`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0916 : ℕ := slot (256 * 54) 4 opRowBatch114

/-- The row `916` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0916_check : opRowCheckAt 916 opRowSums0916 = true := by
  cega

/-- The stored value of the row `917`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0917 : ℕ := slot (256 * 54) 5 opRowBatch114

/-- The row `917` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0917_check : opRowCheckAt 917 opRowSums0917 = true := by
  cega

/-- The stored value of the row `918`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0918 : ℕ := slot (256 * 54) 6 opRowBatch114

/-- The row `918` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0918_check : opRowCheckAt 918 opRowSums0918 = true := by
  cega

/-- The stored value of the row `919`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0919 : ℕ := slot (256 * 54) 7 opRowBatch114

/-- The row `919` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0919_check : opRowCheckAt 919 opRowSums0919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
