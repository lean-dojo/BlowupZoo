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
# The rows `520` to `527` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `520` to `527` add to it?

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

* `forcingRowSums0521` to `forcingRowSums0528`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0521_check` to `forcingRowSums0528_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList065`, `forcingRows_check065`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `521`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0521 : ℕ :=
  computed_nat% (forcingRowSumsAt 521)

/-- The row of the node `521` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0521_check : forcingRowCheckAt 521 forcingRowSums0521 = true := by
  cega

/-- The stored value of the row of the node `522`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0522 : ℕ :=
  computed_nat% (forcingRowSumsAt 522)

/-- The row of the node `522` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0522_check : forcingRowCheckAt 522 forcingRowSums0522 = true := by
  cega

/-- The stored value of the row of the node `523`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0523 : ℕ :=
  computed_nat% (forcingRowSumsAt 523)

/-- The row of the node `523` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0523_check : forcingRowCheckAt 523 forcingRowSums0523 = true := by
  cega

/-- The stored value of the row of the node `524`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0524 : ℕ :=
  computed_nat% (forcingRowSumsAt 524)

/-- The row of the node `524` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0524_check : forcingRowCheckAt 524 forcingRowSums0524 = true := by
  cega

/-- The stored value of the row of the node `525`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0525 : ℕ :=
  computed_nat% (forcingRowSumsAt 525)

/-- The row of the node `525` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0525_check : forcingRowCheckAt 525 forcingRowSums0525 = true := by
  cega

/-- The stored value of the row of the node `526`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0526 : ℕ :=
  computed_nat% (forcingRowSumsAt 526)

/-- The row of the node `526` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0526_check : forcingRowCheckAt 526 forcingRowSums0526 = true := by
  cega

/-- The stored value of the row of the node `527`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0527 : ℕ :=
  computed_nat% (forcingRowSumsAt 527)

/-- The row of the node `527` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0527_check : forcingRowCheckAt 527 forcingRowSums0527 = true := by
  cega

/-- The stored value of the row of the node `528`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0528 : ℕ :=
  computed_nat% (forcingRowSumsAt 528)

/-- The row of the node `528` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0528_check : forcingRowCheckAt 528 forcingRowSums0528 = true := by
  cega

/-- The stored values of the rows `520` to `527`. -/
def forcingRowSumsList065 : List ℕ := [
  forcingRowSums0521, forcingRowSums0522, forcingRowSums0523, forcingRowSums0524,
  forcingRowSums0525, forcingRowSums0526, forcingRowSums0527, forcingRowSums0528]

/-- The rows `520` to `527` pass the kernel check with their stored values. -/
theorem forcingRows_check065 : ∀ r < 8,
    forcingRowCheckAt (520 + r + 1) (forcingRowSumsList065.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0521_check
  · exact forcingRowSums0522_check
  · exact forcingRowSums0523_check
  · exact forcingRowSums0524_check
  · exact forcingRowSums0525_check
  · exact forcingRowSums0526_check
  · exact forcingRowSums0527_check
  · exact forcingRowSums0528_check

end NavierStokes.Nonuniqueness.Exact.November
