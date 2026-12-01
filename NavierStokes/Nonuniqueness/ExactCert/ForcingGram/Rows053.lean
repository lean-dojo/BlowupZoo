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
# The rows `424` to `431` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `424` to `431` add to it?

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

* `forcingRowSums0425` to `forcingRowSums0432`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0425_check` to `forcingRowSums0432_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList053`, `forcingRows_check053`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `425`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0425 : ℕ :=
  computed_nat% (forcingRowSumsAt 425)

/-- The row of the node `425` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0425_check : forcingRowCheckAt 425 forcingRowSums0425 = true := by
  cega

/-- The stored value of the row of the node `426`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0426 : ℕ :=
  computed_nat% (forcingRowSumsAt 426)

/-- The row of the node `426` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0426_check : forcingRowCheckAt 426 forcingRowSums0426 = true := by
  cega

/-- The stored value of the row of the node `427`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0427 : ℕ :=
  computed_nat% (forcingRowSumsAt 427)

/-- The row of the node `427` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0427_check : forcingRowCheckAt 427 forcingRowSums0427 = true := by
  cega

/-- The stored value of the row of the node `428`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0428 : ℕ :=
  computed_nat% (forcingRowSumsAt 428)

/-- The row of the node `428` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0428_check : forcingRowCheckAt 428 forcingRowSums0428 = true := by
  cega

/-- The stored value of the row of the node `429`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0429 : ℕ :=
  computed_nat% (forcingRowSumsAt 429)

/-- The row of the node `429` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0429_check : forcingRowCheckAt 429 forcingRowSums0429 = true := by
  cega

/-- The stored value of the row of the node `430`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0430 : ℕ :=
  computed_nat% (forcingRowSumsAt 430)

/-- The row of the node `430` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0430_check : forcingRowCheckAt 430 forcingRowSums0430 = true := by
  cega

/-- The stored value of the row of the node `431`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0431 : ℕ :=
  computed_nat% (forcingRowSumsAt 431)

/-- The row of the node `431` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0431_check : forcingRowCheckAt 431 forcingRowSums0431 = true := by
  cega

/-- The stored value of the row of the node `432`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0432 : ℕ :=
  computed_nat% (forcingRowSumsAt 432)

/-- The row of the node `432` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0432_check : forcingRowCheckAt 432 forcingRowSums0432 = true := by
  cega

/-- The stored values of the rows `424` to `431`. -/
def forcingRowSumsList053 : List ℕ := [
  forcingRowSums0425, forcingRowSums0426, forcingRowSums0427, forcingRowSums0428,
  forcingRowSums0429, forcingRowSums0430, forcingRowSums0431, forcingRowSums0432]

/-- The rows `424` to `431` pass the kernel check with their stored values. -/
theorem forcingRows_check053 : ∀ r < 8,
    forcingRowCheckAt (424 + r + 1) (forcingRowSumsList053.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0425_check
  · exact forcingRowSums0426_check
  · exact forcingRowSums0427_check
  · exact forcingRowSums0428_check
  · exact forcingRowSums0429_check
  · exact forcingRowSums0430_check
  · exact forcingRowSums0431_check
  · exact forcingRowSums0432_check

end NavierStokes.Nonuniqueness.Exact.November
