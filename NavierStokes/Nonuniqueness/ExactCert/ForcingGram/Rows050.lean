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
# The rows `400` to `407` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `400` to `407` add to it?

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

* `forcingRowSums0401` to `forcingRowSums0408`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0401_check` to `forcingRowSums0408_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList050`, `forcingRows_check050`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `401`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0401 : ℕ :=
  computed_nat% (forcingRowSumsAt 401)

/-- The row of the node `401` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0401_check : forcingRowCheckAt 401 forcingRowSums0401 = true := by
  cega

/-- The stored value of the row of the node `402`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0402 : ℕ :=
  computed_nat% (forcingRowSumsAt 402)

/-- The row of the node `402` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0402_check : forcingRowCheckAt 402 forcingRowSums0402 = true := by
  cega

/-- The stored value of the row of the node `403`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0403 : ℕ :=
  computed_nat% (forcingRowSumsAt 403)

/-- The row of the node `403` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0403_check : forcingRowCheckAt 403 forcingRowSums0403 = true := by
  cega

/-- The stored value of the row of the node `404`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0404 : ℕ :=
  computed_nat% (forcingRowSumsAt 404)

/-- The row of the node `404` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0404_check : forcingRowCheckAt 404 forcingRowSums0404 = true := by
  cega

/-- The stored value of the row of the node `405`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0405 : ℕ :=
  computed_nat% (forcingRowSumsAt 405)

/-- The row of the node `405` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0405_check : forcingRowCheckAt 405 forcingRowSums0405 = true := by
  cega

/-- The stored value of the row of the node `406`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0406 : ℕ :=
  computed_nat% (forcingRowSumsAt 406)

/-- The row of the node `406` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0406_check : forcingRowCheckAt 406 forcingRowSums0406 = true := by
  cega

/-- The stored value of the row of the node `407`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0407 : ℕ :=
  computed_nat% (forcingRowSumsAt 407)

/-- The row of the node `407` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0407_check : forcingRowCheckAt 407 forcingRowSums0407 = true := by
  cega

/-- The stored value of the row of the node `408`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0408 : ℕ :=
  computed_nat% (forcingRowSumsAt 408)

/-- The row of the node `408` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0408_check : forcingRowCheckAt 408 forcingRowSums0408 = true := by
  cega

/-- The stored values of the rows `400` to `407`. -/
def forcingRowSumsList050 : List ℕ := [
  forcingRowSums0401, forcingRowSums0402, forcingRowSums0403, forcingRowSums0404,
  forcingRowSums0405, forcingRowSums0406, forcingRowSums0407, forcingRowSums0408]

/-- The rows `400` to `407` pass the kernel check with their stored values. -/
theorem forcingRows_check050 : ∀ r < 8,
    forcingRowCheckAt (400 + r + 1) (forcingRowSumsList050.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0401_check
  · exact forcingRowSums0402_check
  · exact forcingRowSums0403_check
  · exact forcingRowSums0404_check
  · exact forcingRowSums0405_check
  · exact forcingRowSums0406_check
  · exact forcingRowSums0407_check
  · exact forcingRowSums0408_check

end NavierStokes.Nonuniqueness.Exact.November
