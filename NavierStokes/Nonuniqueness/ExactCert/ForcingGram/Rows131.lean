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
# The rows `1048` to `1055` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1048` to `1055` add to it?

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

* `forcingRowSums1049` to `forcingRowSums1056`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1049_check` to `forcingRowSums1056_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList131`, `forcingRows_check131`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1049`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1049 : ℕ :=
  computed_nat% (forcingRowSumsAt 1049)

/-- The row of the node `1049` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1049_check : forcingRowCheckAt 1049 forcingRowSums1049 = true := by
  cega

/-- The stored value of the row of the node `1050`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1050 : ℕ :=
  computed_nat% (forcingRowSumsAt 1050)

/-- The row of the node `1050` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1050_check : forcingRowCheckAt 1050 forcingRowSums1050 = true := by
  cega

/-- The stored value of the row of the node `1051`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1051 : ℕ :=
  computed_nat% (forcingRowSumsAt 1051)

/-- The row of the node `1051` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1051_check : forcingRowCheckAt 1051 forcingRowSums1051 = true := by
  cega

/-- The stored value of the row of the node `1052`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1052 : ℕ :=
  computed_nat% (forcingRowSumsAt 1052)

/-- The row of the node `1052` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1052_check : forcingRowCheckAt 1052 forcingRowSums1052 = true := by
  cega

/-- The stored value of the row of the node `1053`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1053 : ℕ :=
  computed_nat% (forcingRowSumsAt 1053)

/-- The row of the node `1053` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1053_check : forcingRowCheckAt 1053 forcingRowSums1053 = true := by
  cega

/-- The stored value of the row of the node `1054`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1054 : ℕ :=
  computed_nat% (forcingRowSumsAt 1054)

/-- The row of the node `1054` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1054_check : forcingRowCheckAt 1054 forcingRowSums1054 = true := by
  cega

/-- The stored value of the row of the node `1055`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1055 : ℕ :=
  computed_nat% (forcingRowSumsAt 1055)

/-- The row of the node `1055` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1055_check : forcingRowCheckAt 1055 forcingRowSums1055 = true := by
  cega

/-- The stored value of the row of the node `1056`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1056 : ℕ :=
  computed_nat% (forcingRowSumsAt 1056)

/-- The row of the node `1056` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1056_check : forcingRowCheckAt 1056 forcingRowSums1056 = true := by
  cega

/-- The stored values of the rows `1048` to `1055`. -/
def forcingRowSumsList131 : List ℕ := [
  forcingRowSums1049, forcingRowSums1050, forcingRowSums1051, forcingRowSums1052,
  forcingRowSums1053, forcingRowSums1054, forcingRowSums1055, forcingRowSums1056]

/-- The rows `1048` to `1055` pass the kernel check with their stored values. -/
theorem forcingRows_check131 : ∀ r < 8,
    forcingRowCheckAt (1048 + r + 1) (forcingRowSumsList131.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1049_check
  · exact forcingRowSums1050_check
  · exact forcingRowSums1051_check
  · exact forcingRowSums1052_check
  · exact forcingRowSums1053_check
  · exact forcingRowSums1054_check
  · exact forcingRowSums1055_check
  · exact forcingRowSums1056_check

end NavierStokes.Nonuniqueness.Exact.November
