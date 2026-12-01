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
# The rows `600` to `607` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `600` to `607` add to it?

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

* `forcingRowSums0601` to `forcingRowSums0608`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0601_check` to `forcingRowSums0608_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList075`, `forcingRows_check075`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `601`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0601 : ℕ :=
  computed_nat% (forcingRowSumsAt 601)

/-- The row of the node `601` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0601_check : forcingRowCheckAt 601 forcingRowSums0601 = true := by
  cega

/-- The stored value of the row of the node `602`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0602 : ℕ :=
  computed_nat% (forcingRowSumsAt 602)

/-- The row of the node `602` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0602_check : forcingRowCheckAt 602 forcingRowSums0602 = true := by
  cega

/-- The stored value of the row of the node `603`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0603 : ℕ :=
  computed_nat% (forcingRowSumsAt 603)

/-- The row of the node `603` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0603_check : forcingRowCheckAt 603 forcingRowSums0603 = true := by
  cega

/-- The stored value of the row of the node `604`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0604 : ℕ :=
  computed_nat% (forcingRowSumsAt 604)

/-- The row of the node `604` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0604_check : forcingRowCheckAt 604 forcingRowSums0604 = true := by
  cega

/-- The stored value of the row of the node `605`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0605 : ℕ :=
  computed_nat% (forcingRowSumsAt 605)

/-- The row of the node `605` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0605_check : forcingRowCheckAt 605 forcingRowSums0605 = true := by
  cega

/-- The stored value of the row of the node `606`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0606 : ℕ :=
  computed_nat% (forcingRowSumsAt 606)

/-- The row of the node `606` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0606_check : forcingRowCheckAt 606 forcingRowSums0606 = true := by
  cega

/-- The stored value of the row of the node `607`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0607 : ℕ :=
  computed_nat% (forcingRowSumsAt 607)

/-- The row of the node `607` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0607_check : forcingRowCheckAt 607 forcingRowSums0607 = true := by
  cega

/-- The stored value of the row of the node `608`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0608 : ℕ :=
  computed_nat% (forcingRowSumsAt 608)

/-- The row of the node `608` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0608_check : forcingRowCheckAt 608 forcingRowSums0608 = true := by
  cega

/-- The stored values of the rows `600` to `607`. -/
def forcingRowSumsList075 : List ℕ := [
  forcingRowSums0601, forcingRowSums0602, forcingRowSums0603, forcingRowSums0604,
  forcingRowSums0605, forcingRowSums0606, forcingRowSums0607, forcingRowSums0608]

/-- The rows `600` to `607` pass the kernel check with their stored values. -/
theorem forcingRows_check075 : ∀ r < 8,
    forcingRowCheckAt (600 + r + 1) (forcingRowSumsList075.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0601_check
  · exact forcingRowSums0602_check
  · exact forcingRowSums0603_check
  · exact forcingRowSums0604_check
  · exact forcingRowSums0605_check
  · exact forcingRowSums0606_check
  · exact forcingRowSums0607_check
  · exact forcingRowSums0608_check

end NavierStokes.Nonuniqueness.Exact.November
