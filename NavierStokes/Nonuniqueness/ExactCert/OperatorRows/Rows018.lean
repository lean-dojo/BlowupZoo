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
# The rows `144` to `151` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `144` to `151` add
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

* `opRowBatch018`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0144` to `opRowSums0151`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0144_check` to `opRowSums0151_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `144` to `151`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch018 : ℕ :=
  computed_nat% (opRowBatchAt 144 8)

/-- The stored value of the row `144`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0144 : ℕ := slot (256 * 54) 0 opRowBatch018

/-- The row `144` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0144_check : opRowCheckAt 144 opRowSums0144 = true := by
  cega

/-- The stored value of the row `145`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0145 : ℕ := slot (256 * 54) 1 opRowBatch018

/-- The row `145` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0145_check : opRowCheckAt 145 opRowSums0145 = true := by
  cega

/-- The stored value of the row `146`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0146 : ℕ := slot (256 * 54) 2 opRowBatch018

/-- The row `146` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0146_check : opRowCheckAt 146 opRowSums0146 = true := by
  cega

/-- The stored value of the row `147`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0147 : ℕ := slot (256 * 54) 3 opRowBatch018

/-- The row `147` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0147_check : opRowCheckAt 147 opRowSums0147 = true := by
  cega

/-- The stored value of the row `148`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0148 : ℕ := slot (256 * 54) 4 opRowBatch018

/-- The row `148` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0148_check : opRowCheckAt 148 opRowSums0148 = true := by
  cega

/-- The stored value of the row `149`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0149 : ℕ := slot (256 * 54) 5 opRowBatch018

/-- The row `149` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0149_check : opRowCheckAt 149 opRowSums0149 = true := by
  cega

/-- The stored value of the row `150`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0150 : ℕ := slot (256 * 54) 6 opRowBatch018

/-- The row `150` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0150_check : opRowCheckAt 150 opRowSums0150 = true := by
  cega

/-- The stored value of the row `151`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0151 : ℕ := slot (256 * 54) 7 opRowBatch018

/-- The row `151` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0151_check : opRowCheckAt 151 opRowSums0151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
