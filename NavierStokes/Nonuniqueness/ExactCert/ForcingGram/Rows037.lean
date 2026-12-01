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
# The rows `296` to `303` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `296` to `303` add to it?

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

* `forcingRowSums0297` to `forcingRowSums0304`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0297_check` to `forcingRowSums0304_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList037`, `forcingRows_check037`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `297`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0297 : ℕ :=
  computed_nat% (forcingRowSumsAt 297)

/-- The row of the node `297` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0297_check : forcingRowCheckAt 297 forcingRowSums0297 = true := by
  cega

/-- The stored value of the row of the node `298`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0298 : ℕ :=
  computed_nat% (forcingRowSumsAt 298)

/-- The row of the node `298` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0298_check : forcingRowCheckAt 298 forcingRowSums0298 = true := by
  cega

/-- The stored value of the row of the node `299`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0299 : ℕ :=
  computed_nat% (forcingRowSumsAt 299)

/-- The row of the node `299` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0299_check : forcingRowCheckAt 299 forcingRowSums0299 = true := by
  cega

/-- The stored value of the row of the node `300`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0300 : ℕ :=
  computed_nat% (forcingRowSumsAt 300)

/-- The row of the node `300` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0300_check : forcingRowCheckAt 300 forcingRowSums0300 = true := by
  cega

/-- The stored value of the row of the node `301`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0301 : ℕ :=
  computed_nat% (forcingRowSumsAt 301)

/-- The row of the node `301` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0301_check : forcingRowCheckAt 301 forcingRowSums0301 = true := by
  cega

/-- The stored value of the row of the node `302`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0302 : ℕ :=
  computed_nat% (forcingRowSumsAt 302)

/-- The row of the node `302` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0302_check : forcingRowCheckAt 302 forcingRowSums0302 = true := by
  cega

/-- The stored value of the row of the node `303`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0303 : ℕ :=
  computed_nat% (forcingRowSumsAt 303)

/-- The row of the node `303` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0303_check : forcingRowCheckAt 303 forcingRowSums0303 = true := by
  cega

/-- The stored value of the row of the node `304`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0304 : ℕ :=
  computed_nat% (forcingRowSumsAt 304)

/-- The row of the node `304` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0304_check : forcingRowCheckAt 304 forcingRowSums0304 = true := by
  cega

/-- The stored values of the rows `296` to `303`. -/
def forcingRowSumsList037 : List ℕ := [
  forcingRowSums0297, forcingRowSums0298, forcingRowSums0299, forcingRowSums0300,
  forcingRowSums0301, forcingRowSums0302, forcingRowSums0303, forcingRowSums0304]

/-- The rows `296` to `303` pass the kernel check with their stored values. -/
theorem forcingRows_check037 : ∀ r < 8,
    forcingRowCheckAt (296 + r + 1) (forcingRowSumsList037.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0297_check
  · exact forcingRowSums0298_check
  · exact forcingRowSums0299_check
  · exact forcingRowSums0300_check
  · exact forcingRowSums0301_check
  · exact forcingRowSums0302_check
  · exact forcingRowSums0303_check
  · exact forcingRowSums0304_check

end NavierStokes.Nonuniqueness.Exact.November
