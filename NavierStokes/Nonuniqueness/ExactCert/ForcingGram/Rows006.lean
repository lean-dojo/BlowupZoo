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
# The rows `48` to `55` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `48` to `55` add to it?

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

* `forcingRowSums0049` to `forcingRowSums0056`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0049_check` to `forcingRowSums0056_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList006`, `forcingRows_check006`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `49`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0049 : ℕ :=
  computed_nat% (forcingRowSumsAt 49)

/-- The row of the node `49` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0049_check : forcingRowCheckAt 49 forcingRowSums0049 = true := by
  cega

/-- The stored value of the row of the node `50`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0050 : ℕ :=
  computed_nat% (forcingRowSumsAt 50)

/-- The row of the node `50` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0050_check : forcingRowCheckAt 50 forcingRowSums0050 = true := by
  cega

/-- The stored value of the row of the node `51`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0051 : ℕ :=
  computed_nat% (forcingRowSumsAt 51)

/-- The row of the node `51` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0051_check : forcingRowCheckAt 51 forcingRowSums0051 = true := by
  cega

/-- The stored value of the row of the node `52`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0052 : ℕ :=
  computed_nat% (forcingRowSumsAt 52)

/-- The row of the node `52` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0052_check : forcingRowCheckAt 52 forcingRowSums0052 = true := by
  cega

/-- The stored value of the row of the node `53`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0053 : ℕ :=
  computed_nat% (forcingRowSumsAt 53)

/-- The row of the node `53` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0053_check : forcingRowCheckAt 53 forcingRowSums0053 = true := by
  cega

/-- The stored value of the row of the node `54`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0054 : ℕ :=
  computed_nat% (forcingRowSumsAt 54)

/-- The row of the node `54` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0054_check : forcingRowCheckAt 54 forcingRowSums0054 = true := by
  cega

/-- The stored value of the row of the node `55`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0055 : ℕ :=
  computed_nat% (forcingRowSumsAt 55)

/-- The row of the node `55` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0055_check : forcingRowCheckAt 55 forcingRowSums0055 = true := by
  cega

/-- The stored value of the row of the node `56`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0056 : ℕ :=
  computed_nat% (forcingRowSumsAt 56)

/-- The row of the node `56` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0056_check : forcingRowCheckAt 56 forcingRowSums0056 = true := by
  cega

/-- The stored values of the rows `48` to `55`. -/
def forcingRowSumsList006 : List ℕ := [
  forcingRowSums0049, forcingRowSums0050, forcingRowSums0051, forcingRowSums0052,
  forcingRowSums0053, forcingRowSums0054, forcingRowSums0055, forcingRowSums0056]

/-- The rows `48` to `55` pass the kernel check with their stored values. -/
theorem forcingRows_check006 : ∀ r < 8,
    forcingRowCheckAt (48 + r + 1) (forcingRowSumsList006.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0049_check
  · exact forcingRowSums0050_check
  · exact forcingRowSums0051_check
  · exact forcingRowSums0052_check
  · exact forcingRowSums0053_check
  · exact forcingRowSums0054_check
  · exact forcingRowSums0055_check
  · exact forcingRowSums0056_check

end NavierStokes.Nonuniqueness.Exact.November
