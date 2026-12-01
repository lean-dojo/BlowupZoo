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
# The rows `432` to `439` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `432` to `439` add to it?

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

* `forcingRowSums0433` to `forcingRowSums0440`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0433_check` to `forcingRowSums0440_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList054`, `forcingRows_check054`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `433`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0433 : ℕ :=
  computed_nat% (forcingRowSumsAt 433)

/-- The row of the node `433` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0433_check : forcingRowCheckAt 433 forcingRowSums0433 = true := by
  cega

/-- The stored value of the row of the node `434`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0434 : ℕ :=
  computed_nat% (forcingRowSumsAt 434)

/-- The row of the node `434` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0434_check : forcingRowCheckAt 434 forcingRowSums0434 = true := by
  cega

/-- The stored value of the row of the node `435`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0435 : ℕ :=
  computed_nat% (forcingRowSumsAt 435)

/-- The row of the node `435` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0435_check : forcingRowCheckAt 435 forcingRowSums0435 = true := by
  cega

/-- The stored value of the row of the node `436`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0436 : ℕ :=
  computed_nat% (forcingRowSumsAt 436)

/-- The row of the node `436` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0436_check : forcingRowCheckAt 436 forcingRowSums0436 = true := by
  cega

/-- The stored value of the row of the node `437`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0437 : ℕ :=
  computed_nat% (forcingRowSumsAt 437)

/-- The row of the node `437` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0437_check : forcingRowCheckAt 437 forcingRowSums0437 = true := by
  cega

/-- The stored value of the row of the node `438`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0438 : ℕ :=
  computed_nat% (forcingRowSumsAt 438)

/-- The row of the node `438` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0438_check : forcingRowCheckAt 438 forcingRowSums0438 = true := by
  cega

/-- The stored value of the row of the node `439`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0439 : ℕ :=
  computed_nat% (forcingRowSumsAt 439)

/-- The row of the node `439` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0439_check : forcingRowCheckAt 439 forcingRowSums0439 = true := by
  cega

/-- The stored value of the row of the node `440`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0440 : ℕ :=
  computed_nat% (forcingRowSumsAt 440)

/-- The row of the node `440` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0440_check : forcingRowCheckAt 440 forcingRowSums0440 = true := by
  cega

/-- The stored values of the rows `432` to `439`. -/
def forcingRowSumsList054 : List ℕ := [
  forcingRowSums0433, forcingRowSums0434, forcingRowSums0435, forcingRowSums0436,
  forcingRowSums0437, forcingRowSums0438, forcingRowSums0439, forcingRowSums0440]

/-- The rows `432` to `439` pass the kernel check with their stored values. -/
theorem forcingRows_check054 : ∀ r < 8,
    forcingRowCheckAt (432 + r + 1) (forcingRowSumsList054.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0433_check
  · exact forcingRowSums0434_check
  · exact forcingRowSums0435_check
  · exact forcingRowSums0436_check
  · exact forcingRowSums0437_check
  · exact forcingRowSums0438_check
  · exact forcingRowSums0439_check
  · exact forcingRowSums0440_check

end NavierStokes.Nonuniqueness.Exact.November
