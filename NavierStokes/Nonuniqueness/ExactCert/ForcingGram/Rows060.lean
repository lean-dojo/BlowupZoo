/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel

/-!
# The rows `480` to `487` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `480` to `487` add to it?

## The idea

For each of these rows the matrix of the 18 forcing fields against the raw eigenfunction, divided
by `2⁵⁶` and rounded, and the trace of the matrix against column `0` of the eigenfunction are
computed once by compiled code when this module is elaborated. Nothing is trusted in that step:
the kernel evaluates the matrix itself, from the data rows of the fields, and checks that every
entry is within `2⁵⁶` of `2⁵⁶` times its stored value, that the trace is at most `2⁵⁶` times its
stored value, and that every guard of the row passes. Each row is one declaration, because the
kernel keeps every value that it computes until the end of a declaration.

## Main results

All for one example, the November data.

* `forcingRowSums0481` to `forcingRowSums0488`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0481_check` to `forcingRowSums0488_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList060`, `forcingRows_check060`: the same as a list and one statement for the
  module.

## Relations

`forcingRowCheckAt` and `forcingRowSumsAt` are those of `RowKernel.lean`, for the programs of
`Exact/Transport/NovemberPrograms.lean`. `RowSums.lean` collects the 152 modules. The twin for
the gradient form of (4.80) is `ExactCert/TrialGram/GradRows00.lean`.

## What stays open

That a passed check bounds the form of the row is `forcingRowForm_le_of_budget` (`RowFinal.lean`),
with `eigenRowsNear` (`EigenNear.lean`) for the two bridges of the eigenfunction.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored value of the row of the node `481`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0481 : ℕ :=
  computed_nat% (forcingRowSumsAt 481)

/-- The row of the node `481` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0481_check : forcingRowCheckAt 481 forcingRowSums0481 = true := by
  cega

/-- The stored value of the row of the node `482`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0482 : ℕ :=
  computed_nat% (forcingRowSumsAt 482)

/-- The row of the node `482` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0482_check : forcingRowCheckAt 482 forcingRowSums0482 = true := by
  cega

/-- The stored value of the row of the node `483`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0483 : ℕ :=
  computed_nat% (forcingRowSumsAt 483)

/-- The row of the node `483` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0483_check : forcingRowCheckAt 483 forcingRowSums0483 = true := by
  cega

/-- The stored value of the row of the node `484`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0484 : ℕ :=
  computed_nat% (forcingRowSumsAt 484)

/-- The row of the node `484` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0484_check : forcingRowCheckAt 484 forcingRowSums0484 = true := by
  cega

/-- The stored value of the row of the node `485`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0485 : ℕ :=
  computed_nat% (forcingRowSumsAt 485)

/-- The row of the node `485` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0485_check : forcingRowCheckAt 485 forcingRowSums0485 = true := by
  cega

/-- The stored value of the row of the node `486`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0486 : ℕ :=
  computed_nat% (forcingRowSumsAt 486)

/-- The row of the node `486` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0486_check : forcingRowCheckAt 486 forcingRowSums0486 = true := by
  cega

/-- The stored value of the row of the node `487`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0487 : ℕ :=
  computed_nat% (forcingRowSumsAt 487)

/-- The row of the node `487` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0487_check : forcingRowCheckAt 487 forcingRowSums0487 = true := by
  cega

/-- The stored value of the row of the node `488`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0488 : ℕ :=
  computed_nat% (forcingRowSumsAt 488)

/-- The row of the node `488` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0488_check : forcingRowCheckAt 488 forcingRowSums0488 = true := by
  cega

/-- The stored values of the rows `480` to `487`. -/
def forcingRowSumsList060 : List ℕ := [
  forcingRowSums0481, forcingRowSums0482, forcingRowSums0483, forcingRowSums0484,
  forcingRowSums0485, forcingRowSums0486, forcingRowSums0487, forcingRowSums0488]

/-- The rows `480` to `487` pass the kernel check with their stored values. -/
theorem forcingRows_check060 : ∀ r < 8,
    forcingRowCheckAt (480 + r + 1) (forcingRowSumsList060.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0481_check
  · exact forcingRowSums0482_check
  · exact forcingRowSums0483_check
  · exact forcingRowSums0484_check
  · exact forcingRowSums0485_check
  · exact forcingRowSums0486_check
  · exact forcingRowSums0487_check
  · exact forcingRowSums0488_check

end NavierStokes.Nonuniqueness.Exact.November
