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
# The rows `208` to `215` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `208` to `215` add to it?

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

* `forcingRowSums0209` to `forcingRowSums0216`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0209_check` to `forcingRowSums0216_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList026`, `forcingRows_check026`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `209`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0209 : ℕ :=
  computed_nat% (forcingRowSumsAt 209)

/-- The row of the node `209` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0209_check : forcingRowCheckAt 209 forcingRowSums0209 = true := by
  cega

/-- The stored value of the row of the node `210`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0210 : ℕ :=
  computed_nat% (forcingRowSumsAt 210)

/-- The row of the node `210` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0210_check : forcingRowCheckAt 210 forcingRowSums0210 = true := by
  cega

/-- The stored value of the row of the node `211`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0211 : ℕ :=
  computed_nat% (forcingRowSumsAt 211)

/-- The row of the node `211` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0211_check : forcingRowCheckAt 211 forcingRowSums0211 = true := by
  cega

/-- The stored value of the row of the node `212`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0212 : ℕ :=
  computed_nat% (forcingRowSumsAt 212)

/-- The row of the node `212` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0212_check : forcingRowCheckAt 212 forcingRowSums0212 = true := by
  cega

/-- The stored value of the row of the node `213`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0213 : ℕ :=
  computed_nat% (forcingRowSumsAt 213)

/-- The row of the node `213` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0213_check : forcingRowCheckAt 213 forcingRowSums0213 = true := by
  cega

/-- The stored value of the row of the node `214`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0214 : ℕ :=
  computed_nat% (forcingRowSumsAt 214)

/-- The row of the node `214` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0214_check : forcingRowCheckAt 214 forcingRowSums0214 = true := by
  cega

/-- The stored value of the row of the node `215`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0215 : ℕ :=
  computed_nat% (forcingRowSumsAt 215)

/-- The row of the node `215` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0215_check : forcingRowCheckAt 215 forcingRowSums0215 = true := by
  cega

/-- The stored value of the row of the node `216`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0216 : ℕ :=
  computed_nat% (forcingRowSumsAt 216)

/-- The row of the node `216` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0216_check : forcingRowCheckAt 216 forcingRowSums0216 = true := by
  cega

/-- The stored values of the rows `208` to `215`. -/
def forcingRowSumsList026 : List ℕ := [
  forcingRowSums0209, forcingRowSums0210, forcingRowSums0211, forcingRowSums0212,
  forcingRowSums0213, forcingRowSums0214, forcingRowSums0215, forcingRowSums0216]

/-- The rows `208` to `215` pass the kernel check with their stored values. -/
theorem forcingRows_check026 : ∀ r < 8,
    forcingRowCheckAt (208 + r + 1) (forcingRowSumsList026.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0209_check
  · exact forcingRowSums0210_check
  · exact forcingRowSums0211_check
  · exact forcingRowSums0212_check
  · exact forcingRowSums0213_check
  · exact forcingRowSums0214_check
  · exact forcingRowSums0215_check
  · exact forcingRowSums0216_check

end NavierStokes.Nonuniqueness.Exact.November
