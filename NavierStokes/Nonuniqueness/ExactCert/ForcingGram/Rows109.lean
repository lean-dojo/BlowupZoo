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
# The rows `872` to `879` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `872` to `879` add to it?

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

* `forcingRowSums0873` to `forcingRowSums0880`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0873_check` to `forcingRowSums0880_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList109`, `forcingRows_check109`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `873`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0873 : ℕ :=
  computed_nat% (forcingRowSumsAt 873)

/-- The row of the node `873` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0873_check : forcingRowCheckAt 873 forcingRowSums0873 = true := by
  cega

/-- The stored value of the row of the node `874`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0874 : ℕ :=
  computed_nat% (forcingRowSumsAt 874)

/-- The row of the node `874` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0874_check : forcingRowCheckAt 874 forcingRowSums0874 = true := by
  cega

/-- The stored value of the row of the node `875`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0875 : ℕ :=
  computed_nat% (forcingRowSumsAt 875)

/-- The row of the node `875` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0875_check : forcingRowCheckAt 875 forcingRowSums0875 = true := by
  cega

/-- The stored value of the row of the node `876`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0876 : ℕ :=
  computed_nat% (forcingRowSumsAt 876)

/-- The row of the node `876` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0876_check : forcingRowCheckAt 876 forcingRowSums0876 = true := by
  cega

/-- The stored value of the row of the node `877`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0877 : ℕ :=
  computed_nat% (forcingRowSumsAt 877)

/-- The row of the node `877` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0877_check : forcingRowCheckAt 877 forcingRowSums0877 = true := by
  cega

/-- The stored value of the row of the node `878`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0878 : ℕ :=
  computed_nat% (forcingRowSumsAt 878)

/-- The row of the node `878` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0878_check : forcingRowCheckAt 878 forcingRowSums0878 = true := by
  cega

/-- The stored value of the row of the node `879`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0879 : ℕ :=
  computed_nat% (forcingRowSumsAt 879)

/-- The row of the node `879` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0879_check : forcingRowCheckAt 879 forcingRowSums0879 = true := by
  cega

/-- The stored value of the row of the node `880`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0880 : ℕ :=
  computed_nat% (forcingRowSumsAt 880)

/-- The row of the node `880` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0880_check : forcingRowCheckAt 880 forcingRowSums0880 = true := by
  cega

/-- The stored values of the rows `872` to `879`. -/
def forcingRowSumsList109 : List ℕ := [
  forcingRowSums0873, forcingRowSums0874, forcingRowSums0875, forcingRowSums0876,
  forcingRowSums0877, forcingRowSums0878, forcingRowSums0879, forcingRowSums0880]

/-- The rows `872` to `879` pass the kernel check with their stored values. -/
theorem forcingRows_check109 : ∀ r < 8,
    forcingRowCheckAt (872 + r + 1) (forcingRowSumsList109.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0873_check
  · exact forcingRowSums0874_check
  · exact forcingRowSums0875_check
  · exact forcingRowSums0876_check
  · exact forcingRowSums0877_check
  · exact forcingRowSums0878_check
  · exact forcingRowSums0879_check
  · exact forcingRowSums0880_check

end NavierStokes.Nonuniqueness.Exact.November
