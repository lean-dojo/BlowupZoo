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
# The rows `304` to `311` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `304` to `311` add to it?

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

* `forcingRowSums0305` to `forcingRowSums0312`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0305_check` to `forcingRowSums0312_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList038`, `forcingRows_check038`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `305`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0305 : ℕ :=
  computed_nat% (forcingRowSumsAt 305)

/-- The row of the node `305` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0305_check : forcingRowCheckAt 305 forcingRowSums0305 = true := by
  cega

/-- The stored value of the row of the node `306`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0306 : ℕ :=
  computed_nat% (forcingRowSumsAt 306)

/-- The row of the node `306` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0306_check : forcingRowCheckAt 306 forcingRowSums0306 = true := by
  cega

/-- The stored value of the row of the node `307`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0307 : ℕ :=
  computed_nat% (forcingRowSumsAt 307)

/-- The row of the node `307` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0307_check : forcingRowCheckAt 307 forcingRowSums0307 = true := by
  cega

/-- The stored value of the row of the node `308`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0308 : ℕ :=
  computed_nat% (forcingRowSumsAt 308)

/-- The row of the node `308` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0308_check : forcingRowCheckAt 308 forcingRowSums0308 = true := by
  cega

/-- The stored value of the row of the node `309`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0309 : ℕ :=
  computed_nat% (forcingRowSumsAt 309)

/-- The row of the node `309` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0309_check : forcingRowCheckAt 309 forcingRowSums0309 = true := by
  cega

/-- The stored value of the row of the node `310`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0310 : ℕ :=
  computed_nat% (forcingRowSumsAt 310)

/-- The row of the node `310` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0310_check : forcingRowCheckAt 310 forcingRowSums0310 = true := by
  cega

/-- The stored value of the row of the node `311`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0311 : ℕ :=
  computed_nat% (forcingRowSumsAt 311)

/-- The row of the node `311` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0311_check : forcingRowCheckAt 311 forcingRowSums0311 = true := by
  cega

/-- The stored value of the row of the node `312`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0312 : ℕ :=
  computed_nat% (forcingRowSumsAt 312)

/-- The row of the node `312` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0312_check : forcingRowCheckAt 312 forcingRowSums0312 = true := by
  cega

/-- The stored values of the rows `304` to `311`. -/
def forcingRowSumsList038 : List ℕ := [
  forcingRowSums0305, forcingRowSums0306, forcingRowSums0307, forcingRowSums0308,
  forcingRowSums0309, forcingRowSums0310, forcingRowSums0311, forcingRowSums0312]

/-- The rows `304` to `311` pass the kernel check with their stored values. -/
theorem forcingRows_check038 : ∀ r < 8,
    forcingRowCheckAt (304 + r + 1) (forcingRowSumsList038.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0305_check
  · exact forcingRowSums0306_check
  · exact forcingRowSums0307_check
  · exact forcingRowSums0308_check
  · exact forcingRowSums0309_check
  · exact forcingRowSums0310_check
  · exact forcingRowSums0311_check
  · exact forcingRowSums0312_check

end NavierStokes.Nonuniqueness.Exact.November
