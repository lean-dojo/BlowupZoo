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
# The rows `736` to `743` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `736` to `743` add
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

* `opRowBatch092`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0736` to `opRowSums0743`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0736_check` to `opRowSums0743_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `736` to `743`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch092 : ℕ :=
  computed_nat% (opRowBatchAt 736 8)

/-- The stored value of the row `736`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0736 : ℕ := slot (256 * 54) 0 opRowBatch092

/-- The row `736` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0736_check : opRowCheckAt 736 opRowSums0736 = true := by
  cega

/-- The stored value of the row `737`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0737 : ℕ := slot (256 * 54) 1 opRowBatch092

/-- The row `737` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0737_check : opRowCheckAt 737 opRowSums0737 = true := by
  cega

/-- The stored value of the row `738`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0738 : ℕ := slot (256 * 54) 2 opRowBatch092

/-- The row `738` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0738_check : opRowCheckAt 738 opRowSums0738 = true := by
  cega

/-- The stored value of the row `739`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0739 : ℕ := slot (256 * 54) 3 opRowBatch092

/-- The row `739` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0739_check : opRowCheckAt 739 opRowSums0739 = true := by
  cega

/-- The stored value of the row `740`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0740 : ℕ := slot (256 * 54) 4 opRowBatch092

/-- The row `740` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0740_check : opRowCheckAt 740 opRowSums0740 = true := by
  cega

/-- The stored value of the row `741`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0741 : ℕ := slot (256 * 54) 5 opRowBatch092

/-- The row `741` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0741_check : opRowCheckAt 741 opRowSums0741 = true := by
  cega

/-- The stored value of the row `742`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0742 : ℕ := slot (256 * 54) 6 opRowBatch092

/-- The row `742` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0742_check : opRowCheckAt 742 opRowSums0742 = true := by
  cega

/-- The stored value of the row `743`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0743 : ℕ := slot (256 * 54) 7 opRowBatch092

/-- The row `743` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0743_check : opRowCheckAt 743 opRowSums0743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
