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
# The rows `688` to `695` of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the rows `β_a = a π / 2820`, `a ≤ 1410`. What do the rows `688` to `695` add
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

* `opRowBatch086`: the stored values of the rows in one number, computed during elaboration.
* `opRowSums0688` to `opRowSums0695`: the stored values of the rows, `54` signed
  slots of width `256` each.
* `opRowSums0688_check` to `opRowSums0695_check`: the rows pass `opRowCheckAt`.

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

/-- The stored values of the rows `688` to `695`, one after the other in slots of
`256 * 54` bits. Computed during elaboration. -/
def opRowBatch086 : ℕ :=
  computed_nat% (opRowBatchAt 688 8)

/-- The stored value of the row `688`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0688 : ℕ := slot (256 * 54) 0 opRowBatch086

/-- The row `688` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0688_check : opRowCheckAt 688 opRowSums0688 = true := by
  cega

/-- The stored value of the row `689`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0689 : ℕ := slot (256 * 54) 1 opRowBatch086

/-- The row `689` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0689_check : opRowCheckAt 689 opRowSums0689 = true := by
  cega

/-- The stored value of the row `690`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0690 : ℕ := slot (256 * 54) 2 opRowBatch086

/-- The row `690` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0690_check : opRowCheckAt 690 opRowSums0690 = true := by
  cega

/-- The stored value of the row `691`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0691 : ℕ := slot (256 * 54) 3 opRowBatch086

/-- The row `691` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0691_check : opRowCheckAt 691 opRowSums0691 = true := by
  cega

/-- The stored value of the row `692`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0692 : ℕ := slot (256 * 54) 4 opRowBatch086

/-- The row `692` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0692_check : opRowCheckAt 692 opRowSums0692 = true := by
  cega

/-- The stored value of the row `693`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0693 : ℕ := slot (256 * 54) 5 opRowBatch086

/-- The row `693` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0693_check : opRowCheckAt 693 opRowSums0693 = true := by
  cega

/-- The stored value of the row `694`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0694 : ℕ := slot (256 * 54) 6 opRowBatch086

/-- The row `694` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0694_check : opRowCheckAt 694 opRowSums0694 = true := by
  cega

/-- The stored value of the row `695`: for each of the 18 fields the three forms
of the row over `2^374`, rounded up, in signed slots of width `256`. -/
def opRowSums0695 : ℕ := slot (256 * 54) 7 opRowBatch086

/-- The row `695` passes the kernel check with its stored value. The kernel
evaluates the rows of the 18 fields. -/
theorem opRowSums0695_check : opRowCheckAt 695 opRowSums0695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
