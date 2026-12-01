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
# The rows `56` to `63` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `56` to `63` add to it?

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

* `forcingRowSums0057` to `forcingRowSums0064`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0057_check` to `forcingRowSums0064_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList007`, `forcingRows_check007`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `57`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0057 : ℕ :=
  computed_nat% (forcingRowSumsAt 57)

/-- The row of the node `57` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0057_check : forcingRowCheckAt 57 forcingRowSums0057 = true := by
  cega

/-- The stored value of the row of the node `58`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0058 : ℕ :=
  computed_nat% (forcingRowSumsAt 58)

/-- The row of the node `58` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0058_check : forcingRowCheckAt 58 forcingRowSums0058 = true := by
  cega

/-- The stored value of the row of the node `59`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0059 : ℕ :=
  computed_nat% (forcingRowSumsAt 59)

/-- The row of the node `59` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0059_check : forcingRowCheckAt 59 forcingRowSums0059 = true := by
  cega

/-- The stored value of the row of the node `60`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0060 : ℕ :=
  computed_nat% (forcingRowSumsAt 60)

/-- The row of the node `60` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0060_check : forcingRowCheckAt 60 forcingRowSums0060 = true := by
  cega

/-- The stored value of the row of the node `61`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0061 : ℕ :=
  computed_nat% (forcingRowSumsAt 61)

/-- The row of the node `61` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0061_check : forcingRowCheckAt 61 forcingRowSums0061 = true := by
  cega

/-- The stored value of the row of the node `62`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0062 : ℕ :=
  computed_nat% (forcingRowSumsAt 62)

/-- The row of the node `62` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0062_check : forcingRowCheckAt 62 forcingRowSums0062 = true := by
  cega

/-- The stored value of the row of the node `63`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0063 : ℕ :=
  computed_nat% (forcingRowSumsAt 63)

/-- The row of the node `63` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0063_check : forcingRowCheckAt 63 forcingRowSums0063 = true := by
  cega

/-- The stored value of the row of the node `64`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0064 : ℕ :=
  computed_nat% (forcingRowSumsAt 64)

/-- The row of the node `64` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0064_check : forcingRowCheckAt 64 forcingRowSums0064 = true := by
  cega

/-- The stored values of the rows `56` to `63`. -/
def forcingRowSumsList007 : List ℕ := [
  forcingRowSums0057, forcingRowSums0058, forcingRowSums0059, forcingRowSums0060,
  forcingRowSums0061, forcingRowSums0062, forcingRowSums0063, forcingRowSums0064]

/-- The rows `56` to `63` pass the kernel check with their stored values. -/
theorem forcingRows_check007 : ∀ r < 8,
    forcingRowCheckAt (56 + r + 1) (forcingRowSumsList007.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0057_check
  · exact forcingRowSums0058_check
  · exact forcingRowSums0059_check
  · exact forcingRowSums0060_check
  · exact forcingRowSums0061_check
  · exact forcingRowSums0062_check
  · exact forcingRowSums0063_check
  · exact forcingRowSums0064_check

end NavierStokes.Nonuniqueness.Exact.November
