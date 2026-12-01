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
# The rows `488` to `495` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `488` to `495` add to it?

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

* `forcingRowSums0489` to `forcingRowSums0496`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0489_check` to `forcingRowSums0496_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList061`, `forcingRows_check061`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `489`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0489 : ℕ :=
  computed_nat% (forcingRowSumsAt 489)

/-- The row of the node `489` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0489_check : forcingRowCheckAt 489 forcingRowSums0489 = true := by
  cega

/-- The stored value of the row of the node `490`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0490 : ℕ :=
  computed_nat% (forcingRowSumsAt 490)

/-- The row of the node `490` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0490_check : forcingRowCheckAt 490 forcingRowSums0490 = true := by
  cega

/-- The stored value of the row of the node `491`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0491 : ℕ :=
  computed_nat% (forcingRowSumsAt 491)

/-- The row of the node `491` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0491_check : forcingRowCheckAt 491 forcingRowSums0491 = true := by
  cega

/-- The stored value of the row of the node `492`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0492 : ℕ :=
  computed_nat% (forcingRowSumsAt 492)

/-- The row of the node `492` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0492_check : forcingRowCheckAt 492 forcingRowSums0492 = true := by
  cega

/-- The stored value of the row of the node `493`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0493 : ℕ :=
  computed_nat% (forcingRowSumsAt 493)

/-- The row of the node `493` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0493_check : forcingRowCheckAt 493 forcingRowSums0493 = true := by
  cega

/-- The stored value of the row of the node `494`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0494 : ℕ :=
  computed_nat% (forcingRowSumsAt 494)

/-- The row of the node `494` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0494_check : forcingRowCheckAt 494 forcingRowSums0494 = true := by
  cega

/-- The stored value of the row of the node `495`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0495 : ℕ :=
  computed_nat% (forcingRowSumsAt 495)

/-- The row of the node `495` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0495_check : forcingRowCheckAt 495 forcingRowSums0495 = true := by
  cega

/-- The stored value of the row of the node `496`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0496 : ℕ :=
  computed_nat% (forcingRowSumsAt 496)

/-- The row of the node `496` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0496_check : forcingRowCheckAt 496 forcingRowSums0496 = true := by
  cega

/-- The stored values of the rows `488` to `495`. -/
def forcingRowSumsList061 : List ℕ := [
  forcingRowSums0489, forcingRowSums0490, forcingRowSums0491, forcingRowSums0492,
  forcingRowSums0493, forcingRowSums0494, forcingRowSums0495, forcingRowSums0496]

/-- The rows `488` to `495` pass the kernel check with their stored values. -/
theorem forcingRows_check061 : ∀ r < 8,
    forcingRowCheckAt (488 + r + 1) (forcingRowSumsList061.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0489_check
  · exact forcingRowSums0490_check
  · exact forcingRowSums0491_check
  · exact forcingRowSums0492_check
  · exact forcingRowSums0493_check
  · exact forcingRowSums0494_check
  · exact forcingRowSums0495_check
  · exact forcingRowSums0496_check

end NavierStokes.Nonuniqueness.Exact.November
