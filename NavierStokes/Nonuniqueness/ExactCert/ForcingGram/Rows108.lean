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
# The rows `864` to `871` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `864` to `871` add to it?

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

* `forcingRowSums0865` to `forcingRowSums0872`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0865_check` to `forcingRowSums0872_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList108`, `forcingRows_check108`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `865`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0865 : ℕ :=
  computed_nat% (forcingRowSumsAt 865)

/-- The row of the node `865` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0865_check : forcingRowCheckAt 865 forcingRowSums0865 = true := by
  cega

/-- The stored value of the row of the node `866`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0866 : ℕ :=
  computed_nat% (forcingRowSumsAt 866)

/-- The row of the node `866` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0866_check : forcingRowCheckAt 866 forcingRowSums0866 = true := by
  cega

/-- The stored value of the row of the node `867`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0867 : ℕ :=
  computed_nat% (forcingRowSumsAt 867)

/-- The row of the node `867` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0867_check : forcingRowCheckAt 867 forcingRowSums0867 = true := by
  cega

/-- The stored value of the row of the node `868`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0868 : ℕ :=
  computed_nat% (forcingRowSumsAt 868)

/-- The row of the node `868` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0868_check : forcingRowCheckAt 868 forcingRowSums0868 = true := by
  cega

/-- The stored value of the row of the node `869`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0869 : ℕ :=
  computed_nat% (forcingRowSumsAt 869)

/-- The row of the node `869` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0869_check : forcingRowCheckAt 869 forcingRowSums0869 = true := by
  cega

/-- The stored value of the row of the node `870`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0870 : ℕ :=
  computed_nat% (forcingRowSumsAt 870)

/-- The row of the node `870` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0870_check : forcingRowCheckAt 870 forcingRowSums0870 = true := by
  cega

/-- The stored value of the row of the node `871`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0871 : ℕ :=
  computed_nat% (forcingRowSumsAt 871)

/-- The row of the node `871` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0871_check : forcingRowCheckAt 871 forcingRowSums0871 = true := by
  cega

/-- The stored value of the row of the node `872`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0872 : ℕ :=
  computed_nat% (forcingRowSumsAt 872)

/-- The row of the node `872` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0872_check : forcingRowCheckAt 872 forcingRowSums0872 = true := by
  cega

/-- The stored values of the rows `864` to `871`. -/
def forcingRowSumsList108 : List ℕ := [
  forcingRowSums0865, forcingRowSums0866, forcingRowSums0867, forcingRowSums0868,
  forcingRowSums0869, forcingRowSums0870, forcingRowSums0871, forcingRowSums0872]

/-- The rows `864` to `871` pass the kernel check with their stored values. -/
theorem forcingRows_check108 : ∀ r < 8,
    forcingRowCheckAt (864 + r + 1) (forcingRowSumsList108.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0865_check
  · exact forcingRowSums0866_check
  · exact forcingRowSums0867_check
  · exact forcingRowSums0868_check
  · exact forcingRowSums0869_check
  · exact forcingRowSums0870_check
  · exact forcingRowSums0871_check
  · exact forcingRowSums0872_check

end NavierStokes.Nonuniqueness.Exact.November
