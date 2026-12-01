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
# The rows `1080` to `1087` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1080` to `1087` add to it?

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

* `forcingRowSums1081` to `forcingRowSums1088`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1081_check` to `forcingRowSums1088_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList135`, `forcingRows_check135`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1081`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1081 : ℕ :=
  computed_nat% (forcingRowSumsAt 1081)

/-- The row of the node `1081` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1081_check : forcingRowCheckAt 1081 forcingRowSums1081 = true := by
  cega

/-- The stored value of the row of the node `1082`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1082 : ℕ :=
  computed_nat% (forcingRowSumsAt 1082)

/-- The row of the node `1082` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1082_check : forcingRowCheckAt 1082 forcingRowSums1082 = true := by
  cega

/-- The stored value of the row of the node `1083`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1083 : ℕ :=
  computed_nat% (forcingRowSumsAt 1083)

/-- The row of the node `1083` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1083_check : forcingRowCheckAt 1083 forcingRowSums1083 = true := by
  cega

/-- The stored value of the row of the node `1084`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1084 : ℕ :=
  computed_nat% (forcingRowSumsAt 1084)

/-- The row of the node `1084` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1084_check : forcingRowCheckAt 1084 forcingRowSums1084 = true := by
  cega

/-- The stored value of the row of the node `1085`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1085 : ℕ :=
  computed_nat% (forcingRowSumsAt 1085)

/-- The row of the node `1085` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1085_check : forcingRowCheckAt 1085 forcingRowSums1085 = true := by
  cega

/-- The stored value of the row of the node `1086`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1086 : ℕ :=
  computed_nat% (forcingRowSumsAt 1086)

/-- The row of the node `1086` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1086_check : forcingRowCheckAt 1086 forcingRowSums1086 = true := by
  cega

/-- The stored value of the row of the node `1087`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1087 : ℕ :=
  computed_nat% (forcingRowSumsAt 1087)

/-- The row of the node `1087` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1087_check : forcingRowCheckAt 1087 forcingRowSums1087 = true := by
  cega

/-- The stored value of the row of the node `1088`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1088 : ℕ :=
  computed_nat% (forcingRowSumsAt 1088)

/-- The row of the node `1088` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1088_check : forcingRowCheckAt 1088 forcingRowSums1088 = true := by
  cega

/-- The stored values of the rows `1080` to `1087`. -/
def forcingRowSumsList135 : List ℕ := [
  forcingRowSums1081, forcingRowSums1082, forcingRowSums1083, forcingRowSums1084,
  forcingRowSums1085, forcingRowSums1086, forcingRowSums1087, forcingRowSums1088]

/-- The rows `1080` to `1087` pass the kernel check with their stored values. -/
theorem forcingRows_check135 : ∀ r < 8,
    forcingRowCheckAt (1080 + r + 1) (forcingRowSumsList135.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1081_check
  · exact forcingRowSums1082_check
  · exact forcingRowSums1083_check
  · exact forcingRowSums1084_check
  · exact forcingRowSums1085_check
  · exact forcingRowSums1086_check
  · exact forcingRowSums1087_check
  · exact forcingRowSums1088_check

end NavierStokes.Nonuniqueness.Exact.November
