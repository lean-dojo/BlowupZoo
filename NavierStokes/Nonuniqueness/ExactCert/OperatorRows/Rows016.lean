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
# The rows `128` to `135` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `128` to `135` add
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

* `opRowBatch016`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0128` to `opRowSums0135`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0128_check` to `opRowSums0135_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `128` to `135`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch016 : ℕ :=
  computed_nat% (opRowBatchAt 128 8)

/-- The stored value of the row `128`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0128 : ℕ := slot (256 * 54) 0 opRowBatch016

/-- The row `128` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0128_check : opRowCheckAt 128 opRowSums0128 = true := by
  cega

/-- The stored value of the row `129`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0129 : ℕ := slot (256 * 54) 1 opRowBatch016

/-- The row `129` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0129_check : opRowCheckAt 129 opRowSums0129 = true := by
  cega

/-- The stored value of the row `130`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0130 : ℕ := slot (256 * 54) 2 opRowBatch016

/-- The row `130` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0130_check : opRowCheckAt 130 opRowSums0130 = true := by
  cega

/-- The stored value of the row `131`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0131 : ℕ := slot (256 * 54) 3 opRowBatch016

/-- The row `131` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0131_check : opRowCheckAt 131 opRowSums0131 = true := by
  cega

/-- The stored value of the row `132`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0132 : ℕ := slot (256 * 54) 4 opRowBatch016

/-- The row `132` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0132_check : opRowCheckAt 132 opRowSums0132 = true := by
  cega

/-- The stored value of the row `133`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0133 : ℕ := slot (256 * 54) 5 opRowBatch016

/-- The row `133` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0133_check : opRowCheckAt 133 opRowSums0133 = true := by
  cega

/-- The stored value of the row `134`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0134 : ℕ := slot (256 * 54) 6 opRowBatch016

/-- The row `134` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0134_check : opRowCheckAt 134 opRowSums0134 = true := by
  cega

/-- The stored value of the row `135`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0135 : ℕ := slot (256 * 54) 7 opRowBatch016

/-- The row `135` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0135_check : opRowCheckAt 135 opRowSums0135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
