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
# The rows `888` to `895` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `888` to `895` add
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

* `opRowBatch111`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0888` to `opRowSums0895`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0888_check` to `opRowSums0895_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `888` to `895`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch111 : ℕ :=
  computed_nat% (opRowBatchAt 888 8)

/-- The stored value of the row `888`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0888 : ℕ := slot (256 * 54) 0 opRowBatch111

/-- The row `888` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0888_check : opRowCheckAt 888 opRowSums0888 = true := by
  cega

/-- The stored value of the row `889`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0889 : ℕ := slot (256 * 54) 1 opRowBatch111

/-- The row `889` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0889_check : opRowCheckAt 889 opRowSums0889 = true := by
  cega

/-- The stored value of the row `890`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0890 : ℕ := slot (256 * 54) 2 opRowBatch111

/-- The row `890` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0890_check : opRowCheckAt 890 opRowSums0890 = true := by
  cega

/-- The stored value of the row `891`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0891 : ℕ := slot (256 * 54) 3 opRowBatch111

/-- The row `891` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0891_check : opRowCheckAt 891 opRowSums0891 = true := by
  cega

/-- The stored value of the row `892`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0892 : ℕ := slot (256 * 54) 4 opRowBatch111

/-- The row `892` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0892_check : opRowCheckAt 892 opRowSums0892 = true := by
  cega

/-- The stored value of the row `893`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0893 : ℕ := slot (256 * 54) 5 opRowBatch111

/-- The row `893` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0893_check : opRowCheckAt 893 opRowSums0893 = true := by
  cega

/-- The stored value of the row `894`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0894 : ℕ := slot (256 * 54) 6 opRowBatch111

/-- The row `894` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0894_check : opRowCheckAt 894 opRowSums0894 = true := by
  cega

/-- The stored value of the row `895`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0895 : ℕ := slot (256 * 54) 7 opRowBatch111

/-- The row `895` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0895_check : opRowCheckAt 895 opRowSums0895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
