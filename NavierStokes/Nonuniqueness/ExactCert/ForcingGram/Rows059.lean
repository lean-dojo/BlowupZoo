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
# The rows `472` to `479` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `472` to `479` add to it?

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

* `forcingRowSums0473` to `forcingRowSums0480`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0473_check` to `forcingRowSums0480_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList059`, `forcingRows_check059`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `473`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0473 : ℕ :=
  computed_nat% (forcingRowSumsAt 473)

/-- The row of the node `473` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0473_check : forcingRowCheckAt 473 forcingRowSums0473 = true := by
  cega

/-- The stored value of the row of the node `474`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0474 : ℕ :=
  computed_nat% (forcingRowSumsAt 474)

/-- The row of the node `474` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0474_check : forcingRowCheckAt 474 forcingRowSums0474 = true := by
  cega

/-- The stored value of the row of the node `475`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0475 : ℕ :=
  computed_nat% (forcingRowSumsAt 475)

/-- The row of the node `475` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0475_check : forcingRowCheckAt 475 forcingRowSums0475 = true := by
  cega

/-- The stored value of the row of the node `476`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0476 : ℕ :=
  computed_nat% (forcingRowSumsAt 476)

/-- The row of the node `476` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0476_check : forcingRowCheckAt 476 forcingRowSums0476 = true := by
  cega

/-- The stored value of the row of the node `477`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0477 : ℕ :=
  computed_nat% (forcingRowSumsAt 477)

/-- The row of the node `477` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0477_check : forcingRowCheckAt 477 forcingRowSums0477 = true := by
  cega

/-- The stored value of the row of the node `478`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0478 : ℕ :=
  computed_nat% (forcingRowSumsAt 478)

/-- The row of the node `478` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0478_check : forcingRowCheckAt 478 forcingRowSums0478 = true := by
  cega

/-- The stored value of the row of the node `479`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0479 : ℕ :=
  computed_nat% (forcingRowSumsAt 479)

/-- The row of the node `479` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0479_check : forcingRowCheckAt 479 forcingRowSums0479 = true := by
  cega

/-- The stored value of the row of the node `480`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0480 : ℕ :=
  computed_nat% (forcingRowSumsAt 480)

/-- The row of the node `480` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0480_check : forcingRowCheckAt 480 forcingRowSums0480 = true := by
  cega

/-- The stored values of the rows `472` to `479`. -/
def forcingRowSumsList059 : List ℕ := [
  forcingRowSums0473, forcingRowSums0474, forcingRowSums0475, forcingRowSums0476,
  forcingRowSums0477, forcingRowSums0478, forcingRowSums0479, forcingRowSums0480]

/-- The rows `472` to `479` pass the kernel check with their stored values. -/
theorem forcingRows_check059 : ∀ r < 8,
    forcingRowCheckAt (472 + r + 1) (forcingRowSumsList059.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0473_check
  · exact forcingRowSums0474_check
  · exact forcingRowSums0475_check
  · exact forcingRowSums0476_check
  · exact forcingRowSums0477_check
  · exact forcingRowSums0478_check
  · exact forcingRowSums0479_check
  · exact forcingRowSums0480_check

end NavierStokes.Nonuniqueness.Exact.November
