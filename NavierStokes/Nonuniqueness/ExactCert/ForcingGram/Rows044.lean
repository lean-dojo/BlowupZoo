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
# The rows `352` to `359` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `352` to `359` add to it?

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

* `forcingRowSums0353` to `forcingRowSums0360`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0353_check` to `forcingRowSums0360_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList044`, `forcingRows_check044`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `353`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0353 : ℕ :=
  computed_nat% (forcingRowSumsAt 353)

/-- The row of the node `353` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0353_check : forcingRowCheckAt 353 forcingRowSums0353 = true := by
  cega

/-- The stored value of the row of the node `354`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0354 : ℕ :=
  computed_nat% (forcingRowSumsAt 354)

/-- The row of the node `354` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0354_check : forcingRowCheckAt 354 forcingRowSums0354 = true := by
  cega

/-- The stored value of the row of the node `355`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0355 : ℕ :=
  computed_nat% (forcingRowSumsAt 355)

/-- The row of the node `355` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0355_check : forcingRowCheckAt 355 forcingRowSums0355 = true := by
  cega

/-- The stored value of the row of the node `356`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0356 : ℕ :=
  computed_nat% (forcingRowSumsAt 356)

/-- The row of the node `356` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0356_check : forcingRowCheckAt 356 forcingRowSums0356 = true := by
  cega

/-- The stored value of the row of the node `357`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0357 : ℕ :=
  computed_nat% (forcingRowSumsAt 357)

/-- The row of the node `357` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0357_check : forcingRowCheckAt 357 forcingRowSums0357 = true := by
  cega

/-- The stored value of the row of the node `358`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0358 : ℕ :=
  computed_nat% (forcingRowSumsAt 358)

/-- The row of the node `358` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0358_check : forcingRowCheckAt 358 forcingRowSums0358 = true := by
  cega

/-- The stored value of the row of the node `359`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0359 : ℕ :=
  computed_nat% (forcingRowSumsAt 359)

/-- The row of the node `359` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0359_check : forcingRowCheckAt 359 forcingRowSums0359 = true := by
  cega

/-- The stored value of the row of the node `360`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0360 : ℕ :=
  computed_nat% (forcingRowSumsAt 360)

/-- The row of the node `360` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0360_check : forcingRowCheckAt 360 forcingRowSums0360 = true := by
  cega

/-- The stored values of the rows `352` to `359`. -/
def forcingRowSumsList044 : List ℕ := [
  forcingRowSums0353, forcingRowSums0354, forcingRowSums0355, forcingRowSums0356,
  forcingRowSums0357, forcingRowSums0358, forcingRowSums0359, forcingRowSums0360]

/-- The rows `352` to `359` pass the kernel check with their stored values. -/
theorem forcingRows_check044 : ∀ r < 8,
    forcingRowCheckAt (352 + r + 1) (forcingRowSumsList044.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0353_check
  · exact forcingRowSums0354_check
  · exact forcingRowSums0355_check
  · exact forcingRowSums0356_check
  · exact forcingRowSums0357_check
  · exact forcingRowSums0358_check
  · exact forcingRowSums0359_check
  · exact forcingRowSums0360_check

end NavierStokes.Nonuniqueness.Exact.November
