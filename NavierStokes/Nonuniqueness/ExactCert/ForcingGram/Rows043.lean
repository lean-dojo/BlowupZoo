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
# The rows `344` to `351` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `344` to `351` add to it?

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

* `forcingRowSums0345` to `forcingRowSums0352`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0345_check` to `forcingRowSums0352_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList043`, `forcingRows_check043`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `345`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0345 : ℕ :=
  computed_nat% (forcingRowSumsAt 345)

/-- The row of the node `345` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0345_check : forcingRowCheckAt 345 forcingRowSums0345 = true := by
  cega

/-- The stored value of the row of the node `346`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0346 : ℕ :=
  computed_nat% (forcingRowSumsAt 346)

/-- The row of the node `346` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0346_check : forcingRowCheckAt 346 forcingRowSums0346 = true := by
  cega

/-- The stored value of the row of the node `347`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0347 : ℕ :=
  computed_nat% (forcingRowSumsAt 347)

/-- The row of the node `347` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0347_check : forcingRowCheckAt 347 forcingRowSums0347 = true := by
  cega

/-- The stored value of the row of the node `348`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0348 : ℕ :=
  computed_nat% (forcingRowSumsAt 348)

/-- The row of the node `348` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0348_check : forcingRowCheckAt 348 forcingRowSums0348 = true := by
  cega

/-- The stored value of the row of the node `349`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0349 : ℕ :=
  computed_nat% (forcingRowSumsAt 349)

/-- The row of the node `349` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0349_check : forcingRowCheckAt 349 forcingRowSums0349 = true := by
  cega

/-- The stored value of the row of the node `350`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0350 : ℕ :=
  computed_nat% (forcingRowSumsAt 350)

/-- The row of the node `350` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0350_check : forcingRowCheckAt 350 forcingRowSums0350 = true := by
  cega

/-- The stored value of the row of the node `351`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0351 : ℕ :=
  computed_nat% (forcingRowSumsAt 351)

/-- The row of the node `351` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0351_check : forcingRowCheckAt 351 forcingRowSums0351 = true := by
  cega

/-- The stored value of the row of the node `352`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0352 : ℕ :=
  computed_nat% (forcingRowSumsAt 352)

/-- The row of the node `352` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0352_check : forcingRowCheckAt 352 forcingRowSums0352 = true := by
  cega

/-- The stored values of the rows `344` to `351`. -/
def forcingRowSumsList043 : List ℕ := [
  forcingRowSums0345, forcingRowSums0346, forcingRowSums0347, forcingRowSums0348,
  forcingRowSums0349, forcingRowSums0350, forcingRowSums0351, forcingRowSums0352]

/-- The rows `344` to `351` pass the kernel check with their stored values. -/
theorem forcingRows_check043 : ∀ r < 8,
    forcingRowCheckAt (344 + r + 1) (forcingRowSumsList043.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0345_check
  · exact forcingRowSums0346_check
  · exact forcingRowSums0347_check
  · exact forcingRowSums0348_check
  · exact forcingRowSums0349_check
  · exact forcingRowSums0350_check
  · exact forcingRowSums0351_check
  · exact forcingRowSums0352_check

end NavierStokes.Nonuniqueness.Exact.November
