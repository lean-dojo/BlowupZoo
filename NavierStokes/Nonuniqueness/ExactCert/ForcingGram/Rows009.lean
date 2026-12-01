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
# The rows `72` to `79` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `72` to `79` add to it?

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

* `forcingRowSums0073` to `forcingRowSums0080`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0073_check` to `forcingRowSums0080_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList009`, `forcingRows_check009`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `73`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0073 : ℕ :=
  computed_nat% (forcingRowSumsAt 73)

/-- The row of the node `73` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0073_check : forcingRowCheckAt 73 forcingRowSums0073 = true := by
  cega

/-- The stored value of the row of the node `74`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0074 : ℕ :=
  computed_nat% (forcingRowSumsAt 74)

/-- The row of the node `74` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0074_check : forcingRowCheckAt 74 forcingRowSums0074 = true := by
  cega

/-- The stored value of the row of the node `75`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0075 : ℕ :=
  computed_nat% (forcingRowSumsAt 75)

/-- The row of the node `75` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0075_check : forcingRowCheckAt 75 forcingRowSums0075 = true := by
  cega

/-- The stored value of the row of the node `76`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0076 : ℕ :=
  computed_nat% (forcingRowSumsAt 76)

/-- The row of the node `76` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0076_check : forcingRowCheckAt 76 forcingRowSums0076 = true := by
  cega

/-- The stored value of the row of the node `77`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0077 : ℕ :=
  computed_nat% (forcingRowSumsAt 77)

/-- The row of the node `77` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0077_check : forcingRowCheckAt 77 forcingRowSums0077 = true := by
  cega

/-- The stored value of the row of the node `78`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0078 : ℕ :=
  computed_nat% (forcingRowSumsAt 78)

/-- The row of the node `78` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0078_check : forcingRowCheckAt 78 forcingRowSums0078 = true := by
  cega

/-- The stored value of the row of the node `79`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0079 : ℕ :=
  computed_nat% (forcingRowSumsAt 79)

/-- The row of the node `79` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0079_check : forcingRowCheckAt 79 forcingRowSums0079 = true := by
  cega

/-- The stored value of the row of the node `80`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0080 : ℕ :=
  computed_nat% (forcingRowSumsAt 80)

/-- The row of the node `80` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0080_check : forcingRowCheckAt 80 forcingRowSums0080 = true := by
  cega

/-- The stored values of the rows `72` to `79`. -/
def forcingRowSumsList009 : List ℕ := [
  forcingRowSums0073, forcingRowSums0074, forcingRowSums0075, forcingRowSums0076,
  forcingRowSums0077, forcingRowSums0078, forcingRowSums0079, forcingRowSums0080]

/-- The rows `72` to `79` pass the kernel check with their stored values. -/
theorem forcingRows_check009 : ∀ r < 8,
    forcingRowCheckAt (72 + r + 1) (forcingRowSumsList009.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0073_check
  · exact forcingRowSums0074_check
  · exact forcingRowSums0075_check
  · exact forcingRowSums0076_check
  · exact forcingRowSums0077_check
  · exact forcingRowSums0078_check
  · exact forcingRowSums0079_check
  · exact forcingRowSums0080_check

end NavierStokes.Nonuniqueness.Exact.November
