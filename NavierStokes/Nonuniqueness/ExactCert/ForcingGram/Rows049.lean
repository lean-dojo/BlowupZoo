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
# The rows `392` to `399` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `392` to `399` add to it?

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

* `forcingRowSums0393` to `forcingRowSums0400`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0393_check` to `forcingRowSums0400_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList049`, `forcingRows_check049`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `393`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0393 : ℕ :=
  computed_nat% (forcingRowSumsAt 393)

/-- The row of the node `393` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0393_check : forcingRowCheckAt 393 forcingRowSums0393 = true := by
  cega

/-- The stored value of the row of the node `394`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0394 : ℕ :=
  computed_nat% (forcingRowSumsAt 394)

/-- The row of the node `394` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0394_check : forcingRowCheckAt 394 forcingRowSums0394 = true := by
  cega

/-- The stored value of the row of the node `395`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0395 : ℕ :=
  computed_nat% (forcingRowSumsAt 395)

/-- The row of the node `395` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0395_check : forcingRowCheckAt 395 forcingRowSums0395 = true := by
  cega

/-- The stored value of the row of the node `396`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0396 : ℕ :=
  computed_nat% (forcingRowSumsAt 396)

/-- The row of the node `396` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0396_check : forcingRowCheckAt 396 forcingRowSums0396 = true := by
  cega

/-- The stored value of the row of the node `397`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0397 : ℕ :=
  computed_nat% (forcingRowSumsAt 397)

/-- The row of the node `397` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0397_check : forcingRowCheckAt 397 forcingRowSums0397 = true := by
  cega

/-- The stored value of the row of the node `398`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0398 : ℕ :=
  computed_nat% (forcingRowSumsAt 398)

/-- The row of the node `398` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0398_check : forcingRowCheckAt 398 forcingRowSums0398 = true := by
  cega

/-- The stored value of the row of the node `399`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0399 : ℕ :=
  computed_nat% (forcingRowSumsAt 399)

/-- The row of the node `399` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0399_check : forcingRowCheckAt 399 forcingRowSums0399 = true := by
  cega

/-- The stored value of the row of the node `400`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0400 : ℕ :=
  computed_nat% (forcingRowSumsAt 400)

/-- The row of the node `400` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0400_check : forcingRowCheckAt 400 forcingRowSums0400 = true := by
  cega

/-- The stored values of the rows `392` to `399`. -/
def forcingRowSumsList049 : List ℕ := [
  forcingRowSums0393, forcingRowSums0394, forcingRowSums0395, forcingRowSums0396,
  forcingRowSums0397, forcingRowSums0398, forcingRowSums0399, forcingRowSums0400]

/-- The rows `392` to `399` pass the kernel check with their stored values. -/
theorem forcingRows_check049 : ∀ r < 8,
    forcingRowCheckAt (392 + r + 1) (forcingRowSumsList049.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0393_check
  · exact forcingRowSums0394_check
  · exact forcingRowSums0395_check
  · exact forcingRowSums0396_check
  · exact forcingRowSums0397_check
  · exact forcingRowSums0398_check
  · exact forcingRowSums0399_check
  · exact forcingRowSums0400_check

end NavierStokes.Nonuniqueness.Exact.November
