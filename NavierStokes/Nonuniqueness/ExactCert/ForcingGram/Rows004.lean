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
# The rows `32` to `39` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `32` to `39` add to it?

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

* `forcingRowSums0033` to `forcingRowSums0040`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0033_check` to `forcingRowSums0040_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList004`, `forcingRows_check004`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `33`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0033 : ℕ :=
  computed_nat% (forcingRowSumsAt 33)

/-- The row of the node `33` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0033_check : forcingRowCheckAt 33 forcingRowSums0033 = true := by
  cega

/-- The stored value of the row of the node `34`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0034 : ℕ :=
  computed_nat% (forcingRowSumsAt 34)

/-- The row of the node `34` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0034_check : forcingRowCheckAt 34 forcingRowSums0034 = true := by
  cega

/-- The stored value of the row of the node `35`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0035 : ℕ :=
  computed_nat% (forcingRowSumsAt 35)

/-- The row of the node `35` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0035_check : forcingRowCheckAt 35 forcingRowSums0035 = true := by
  cega

/-- The stored value of the row of the node `36`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0036 : ℕ :=
  computed_nat% (forcingRowSumsAt 36)

/-- The row of the node `36` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0036_check : forcingRowCheckAt 36 forcingRowSums0036 = true := by
  cega

/-- The stored value of the row of the node `37`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0037 : ℕ :=
  computed_nat% (forcingRowSumsAt 37)

/-- The row of the node `37` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0037_check : forcingRowCheckAt 37 forcingRowSums0037 = true := by
  cega

/-- The stored value of the row of the node `38`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0038 : ℕ :=
  computed_nat% (forcingRowSumsAt 38)

/-- The row of the node `38` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0038_check : forcingRowCheckAt 38 forcingRowSums0038 = true := by
  cega

/-- The stored value of the row of the node `39`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0039 : ℕ :=
  computed_nat% (forcingRowSumsAt 39)

/-- The row of the node `39` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0039_check : forcingRowCheckAt 39 forcingRowSums0039 = true := by
  cega

/-- The stored value of the row of the node `40`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0040 : ℕ :=
  computed_nat% (forcingRowSumsAt 40)

/-- The row of the node `40` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0040_check : forcingRowCheckAt 40 forcingRowSums0040 = true := by
  cega

/-- The stored values of the rows `32` to `39`. -/
def forcingRowSumsList004 : List ℕ := [
  forcingRowSums0033, forcingRowSums0034, forcingRowSums0035, forcingRowSums0036,
  forcingRowSums0037, forcingRowSums0038, forcingRowSums0039, forcingRowSums0040]

/-- The rows `32` to `39` pass the kernel check with their stored values. -/
theorem forcingRows_check004 : ∀ r < 8,
    forcingRowCheckAt (32 + r + 1) (forcingRowSumsList004.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0033_check
  · exact forcingRowSums0034_check
  · exact forcingRowSums0035_check
  · exact forcingRowSums0036_check
  · exact forcingRowSums0037_check
  · exact forcingRowSums0038_check
  · exact forcingRowSums0039_check
  · exact forcingRowSums0040_check

end NavierStokes.Nonuniqueness.Exact.November
