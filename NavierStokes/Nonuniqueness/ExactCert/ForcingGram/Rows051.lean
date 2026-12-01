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
# The rows `408` to `415` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `408` to `415` add to it?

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

* `forcingRowSums0409` to `forcingRowSums0416`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0409_check` to `forcingRowSums0416_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList051`, `forcingRows_check051`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `409`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0409 : ℕ :=
  computed_nat% (forcingRowSumsAt 409)

/-- The row of the node `409` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0409_check : forcingRowCheckAt 409 forcingRowSums0409 = true := by
  cega

/-- The stored value of the row of the node `410`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0410 : ℕ :=
  computed_nat% (forcingRowSumsAt 410)

/-- The row of the node `410` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0410_check : forcingRowCheckAt 410 forcingRowSums0410 = true := by
  cega

/-- The stored value of the row of the node `411`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0411 : ℕ :=
  computed_nat% (forcingRowSumsAt 411)

/-- The row of the node `411` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0411_check : forcingRowCheckAt 411 forcingRowSums0411 = true := by
  cega

/-- The stored value of the row of the node `412`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0412 : ℕ :=
  computed_nat% (forcingRowSumsAt 412)

/-- The row of the node `412` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0412_check : forcingRowCheckAt 412 forcingRowSums0412 = true := by
  cega

/-- The stored value of the row of the node `413`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0413 : ℕ :=
  computed_nat% (forcingRowSumsAt 413)

/-- The row of the node `413` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0413_check : forcingRowCheckAt 413 forcingRowSums0413 = true := by
  cega

/-- The stored value of the row of the node `414`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0414 : ℕ :=
  computed_nat% (forcingRowSumsAt 414)

/-- The row of the node `414` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0414_check : forcingRowCheckAt 414 forcingRowSums0414 = true := by
  cega

/-- The stored value of the row of the node `415`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0415 : ℕ :=
  computed_nat% (forcingRowSumsAt 415)

/-- The row of the node `415` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0415_check : forcingRowCheckAt 415 forcingRowSums0415 = true := by
  cega

/-- The stored value of the row of the node `416`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0416 : ℕ :=
  computed_nat% (forcingRowSumsAt 416)

/-- The row of the node `416` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0416_check : forcingRowCheckAt 416 forcingRowSums0416 = true := by
  cega

/-- The stored values of the rows `408` to `415`. -/
def forcingRowSumsList051 : List ℕ := [
  forcingRowSums0409, forcingRowSums0410, forcingRowSums0411, forcingRowSums0412,
  forcingRowSums0413, forcingRowSums0414, forcingRowSums0415, forcingRowSums0416]

/-- The rows `408` to `415` pass the kernel check with their stored values. -/
theorem forcingRows_check051 : ∀ r < 8,
    forcingRowCheckAt (408 + r + 1) (forcingRowSumsList051.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0409_check
  · exact forcingRowSums0410_check
  · exact forcingRowSums0411_check
  · exact forcingRowSums0412_check
  · exact forcingRowSums0413_check
  · exact forcingRowSums0414_check
  · exact forcingRowSums0415_check
  · exact forcingRowSums0416_check

end NavierStokes.Nonuniqueness.Exact.November
