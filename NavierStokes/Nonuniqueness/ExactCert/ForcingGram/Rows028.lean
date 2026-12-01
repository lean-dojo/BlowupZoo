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
# The rows `224` to `231` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `224` to `231` add to it?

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

* `forcingRowSums0225` to `forcingRowSums0232`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0225_check` to `forcingRowSums0232_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList028`, `forcingRows_check028`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `225`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0225 : ℕ :=
  computed_nat% (forcingRowSumsAt 225)

/-- The row of the node `225` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0225_check : forcingRowCheckAt 225 forcingRowSums0225 = true := by
  cega

/-- The stored value of the row of the node `226`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0226 : ℕ :=
  computed_nat% (forcingRowSumsAt 226)

/-- The row of the node `226` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0226_check : forcingRowCheckAt 226 forcingRowSums0226 = true := by
  cega

/-- The stored value of the row of the node `227`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0227 : ℕ :=
  computed_nat% (forcingRowSumsAt 227)

/-- The row of the node `227` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0227_check : forcingRowCheckAt 227 forcingRowSums0227 = true := by
  cega

/-- The stored value of the row of the node `228`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0228 : ℕ :=
  computed_nat% (forcingRowSumsAt 228)

/-- The row of the node `228` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0228_check : forcingRowCheckAt 228 forcingRowSums0228 = true := by
  cega

/-- The stored value of the row of the node `229`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0229 : ℕ :=
  computed_nat% (forcingRowSumsAt 229)

/-- The row of the node `229` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0229_check : forcingRowCheckAt 229 forcingRowSums0229 = true := by
  cega

/-- The stored value of the row of the node `230`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0230 : ℕ :=
  computed_nat% (forcingRowSumsAt 230)

/-- The row of the node `230` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0230_check : forcingRowCheckAt 230 forcingRowSums0230 = true := by
  cega

/-- The stored value of the row of the node `231`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0231 : ℕ :=
  computed_nat% (forcingRowSumsAt 231)

/-- The row of the node `231` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0231_check : forcingRowCheckAt 231 forcingRowSums0231 = true := by
  cega

/-- The stored value of the row of the node `232`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0232 : ℕ :=
  computed_nat% (forcingRowSumsAt 232)

/-- The row of the node `232` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0232_check : forcingRowCheckAt 232 forcingRowSums0232 = true := by
  cega

/-- The stored values of the rows `224` to `231`. -/
def forcingRowSumsList028 : List ℕ := [
  forcingRowSums0225, forcingRowSums0226, forcingRowSums0227, forcingRowSums0228,
  forcingRowSums0229, forcingRowSums0230, forcingRowSums0231, forcingRowSums0232]

/-- The rows `224` to `231` pass the kernel check with their stored values. -/
theorem forcingRows_check028 : ∀ r < 8,
    forcingRowCheckAt (224 + r + 1) (forcingRowSumsList028.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0225_check
  · exact forcingRowSums0226_check
  · exact forcingRowSums0227_check
  · exact forcingRowSums0228_check
  · exact forcingRowSums0229_check
  · exact forcingRowSums0230_check
  · exact forcingRowSums0231_check
  · exact forcingRowSums0232_check

end NavierStokes.Nonuniqueness.Exact.November
