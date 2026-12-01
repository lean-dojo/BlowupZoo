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
# The rows `192` to `199` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `192` to `199` add to it?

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

* `forcingRowSums0193` to `forcingRowSums0200`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0193_check` to `forcingRowSums0200_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList024`, `forcingRows_check024`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `193`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0193 : ℕ :=
  computed_nat% (forcingRowSumsAt 193)

/-- The row of the node `193` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0193_check : forcingRowCheckAt 193 forcingRowSums0193 = true := by
  cega

/-- The stored value of the row of the node `194`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0194 : ℕ :=
  computed_nat% (forcingRowSumsAt 194)

/-- The row of the node `194` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0194_check : forcingRowCheckAt 194 forcingRowSums0194 = true := by
  cega

/-- The stored value of the row of the node `195`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0195 : ℕ :=
  computed_nat% (forcingRowSumsAt 195)

/-- The row of the node `195` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0195_check : forcingRowCheckAt 195 forcingRowSums0195 = true := by
  cega

/-- The stored value of the row of the node `196`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0196 : ℕ :=
  computed_nat% (forcingRowSumsAt 196)

/-- The row of the node `196` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0196_check : forcingRowCheckAt 196 forcingRowSums0196 = true := by
  cega

/-- The stored value of the row of the node `197`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0197 : ℕ :=
  computed_nat% (forcingRowSumsAt 197)

/-- The row of the node `197` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0197_check : forcingRowCheckAt 197 forcingRowSums0197 = true := by
  cega

/-- The stored value of the row of the node `198`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0198 : ℕ :=
  computed_nat% (forcingRowSumsAt 198)

/-- The row of the node `198` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0198_check : forcingRowCheckAt 198 forcingRowSums0198 = true := by
  cega

/-- The stored value of the row of the node `199`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0199 : ℕ :=
  computed_nat% (forcingRowSumsAt 199)

/-- The row of the node `199` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0199_check : forcingRowCheckAt 199 forcingRowSums0199 = true := by
  cega

/-- The stored value of the row of the node `200`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0200 : ℕ :=
  computed_nat% (forcingRowSumsAt 200)

/-- The row of the node `200` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0200_check : forcingRowCheckAt 200 forcingRowSums0200 = true := by
  cega

/-- The stored values of the rows `192` to `199`. -/
def forcingRowSumsList024 : List ℕ := [
  forcingRowSums0193, forcingRowSums0194, forcingRowSums0195, forcingRowSums0196,
  forcingRowSums0197, forcingRowSums0198, forcingRowSums0199, forcingRowSums0200]

/-- The rows `192` to `199` pass the kernel check with their stored values. -/
theorem forcingRows_check024 : ∀ r < 8,
    forcingRowCheckAt (192 + r + 1) (forcingRowSumsList024.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0193_check
  · exact forcingRowSums0194_check
  · exact forcingRowSums0195_check
  · exact forcingRowSums0196_check
  · exact forcingRowSums0197_check
  · exact forcingRowSums0198_check
  · exact forcingRowSums0199_check
  · exact forcingRowSums0200_check

end NavierStokes.Nonuniqueness.Exact.November
