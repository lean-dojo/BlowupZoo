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
# The rows `704` to `711` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `704` to `711` add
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

* `opRowBatch088`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0704` to `opRowSums0711`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0704_check` to `opRowSums0711_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `704` to `711`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch088 : ℕ :=
  computed_nat% (opRowBatchAt 704 8)

/-- The stored value of the row `704`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0704 : ℕ := slot (256 * 54) 0 opRowBatch088

/-- The row `704` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0704_check : opRowCheckAt 704 opRowSums0704 = true := by
  cega

/-- The stored value of the row `705`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0705 : ℕ := slot (256 * 54) 1 opRowBatch088

/-- The row `705` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0705_check : opRowCheckAt 705 opRowSums0705 = true := by
  cega

/-- The stored value of the row `706`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0706 : ℕ := slot (256 * 54) 2 opRowBatch088

/-- The row `706` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0706_check : opRowCheckAt 706 opRowSums0706 = true := by
  cega

/-- The stored value of the row `707`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0707 : ℕ := slot (256 * 54) 3 opRowBatch088

/-- The row `707` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0707_check : opRowCheckAt 707 opRowSums0707 = true := by
  cega

/-- The stored value of the row `708`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0708 : ℕ := slot (256 * 54) 4 opRowBatch088

/-- The row `708` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0708_check : opRowCheckAt 708 opRowSums0708 = true := by
  cega

/-- The stored value of the row `709`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0709 : ℕ := slot (256 * 54) 5 opRowBatch088

/-- The row `709` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0709_check : opRowCheckAt 709 opRowSums0709 = true := by
  cega

/-- The stored value of the row `710`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0710 : ℕ := slot (256 * 54) 6 opRowBatch088

/-- The row `710` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0710_check : opRowCheckAt 710 opRowSums0710 = true := by
  cega

/-- The stored value of the row `711`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0711 : ℕ := slot (256 * 54) 7 opRowBatch088

/-- The row `711` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0711_check : opRowCheckAt 711 opRowSums0711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
