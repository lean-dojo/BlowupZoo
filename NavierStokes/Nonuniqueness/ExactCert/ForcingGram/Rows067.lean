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
# The rows `536` to `543` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `536` to `543` add to it?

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

* `forcingRowSums0537` to `forcingRowSums0544`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0537_check` to `forcingRowSums0544_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList067`, `forcingRows_check067`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `537`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0537 : ℕ :=
  computed_nat% (forcingRowSumsAt 537)

/-- The row of the node `537` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0537_check : forcingRowCheckAt 537 forcingRowSums0537 = true := by
  cega

/-- The stored value of the row of the node `538`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0538 : ℕ :=
  computed_nat% (forcingRowSumsAt 538)

/-- The row of the node `538` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0538_check : forcingRowCheckAt 538 forcingRowSums0538 = true := by
  cega

/-- The stored value of the row of the node `539`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0539 : ℕ :=
  computed_nat% (forcingRowSumsAt 539)

/-- The row of the node `539` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0539_check : forcingRowCheckAt 539 forcingRowSums0539 = true := by
  cega

/-- The stored value of the row of the node `540`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0540 : ℕ :=
  computed_nat% (forcingRowSumsAt 540)

/-- The row of the node `540` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0540_check : forcingRowCheckAt 540 forcingRowSums0540 = true := by
  cega

/-- The stored value of the row of the node `541`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0541 : ℕ :=
  computed_nat% (forcingRowSumsAt 541)

/-- The row of the node `541` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0541_check : forcingRowCheckAt 541 forcingRowSums0541 = true := by
  cega

/-- The stored value of the row of the node `542`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0542 : ℕ :=
  computed_nat% (forcingRowSumsAt 542)

/-- The row of the node `542` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0542_check : forcingRowCheckAt 542 forcingRowSums0542 = true := by
  cega

/-- The stored value of the row of the node `543`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0543 : ℕ :=
  computed_nat% (forcingRowSumsAt 543)

/-- The row of the node `543` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0543_check : forcingRowCheckAt 543 forcingRowSums0543 = true := by
  cega

/-- The stored value of the row of the node `544`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0544 : ℕ :=
  computed_nat% (forcingRowSumsAt 544)

/-- The row of the node `544` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0544_check : forcingRowCheckAt 544 forcingRowSums0544 = true := by
  cega

/-- The stored values of the rows `536` to `543`. -/
def forcingRowSumsList067 : List ℕ := [
  forcingRowSums0537, forcingRowSums0538, forcingRowSums0539, forcingRowSums0540,
  forcingRowSums0541, forcingRowSums0542, forcingRowSums0543, forcingRowSums0544]

/-- The rows `536` to `543` pass the kernel check with their stored values. -/
theorem forcingRows_check067 : ∀ r < 8,
    forcingRowCheckAt (536 + r + 1) (forcingRowSumsList067.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0537_check
  · exact forcingRowSums0538_check
  · exact forcingRowSums0539_check
  · exact forcingRowSums0540_check
  · exact forcingRowSums0541_check
  · exact forcingRowSums0542_check
  · exact forcingRowSums0543_check
  · exact forcingRowSums0544_check

end NavierStokes.Nonuniqueness.Exact.November
