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
# The rows `1064` to `1071` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1064` to `1071` add to it?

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

* `forcingRowSums1065` to `forcingRowSums1072`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1065_check` to `forcingRowSums1072_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList133`, `forcingRows_check133`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1065`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1065 : ℕ :=
  computed_nat% (forcingRowSumsAt 1065)

/-- The row of the node `1065` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1065_check : forcingRowCheckAt 1065 forcingRowSums1065 = true := by
  cega

/-- The stored value of the row of the node `1066`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1066 : ℕ :=
  computed_nat% (forcingRowSumsAt 1066)

/-- The row of the node `1066` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1066_check : forcingRowCheckAt 1066 forcingRowSums1066 = true := by
  cega

/-- The stored value of the row of the node `1067`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1067 : ℕ :=
  computed_nat% (forcingRowSumsAt 1067)

/-- The row of the node `1067` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1067_check : forcingRowCheckAt 1067 forcingRowSums1067 = true := by
  cega

/-- The stored value of the row of the node `1068`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1068 : ℕ :=
  computed_nat% (forcingRowSumsAt 1068)

/-- The row of the node `1068` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1068_check : forcingRowCheckAt 1068 forcingRowSums1068 = true := by
  cega

/-- The stored value of the row of the node `1069`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1069 : ℕ :=
  computed_nat% (forcingRowSumsAt 1069)

/-- The row of the node `1069` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1069_check : forcingRowCheckAt 1069 forcingRowSums1069 = true := by
  cega

/-- The stored value of the row of the node `1070`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1070 : ℕ :=
  computed_nat% (forcingRowSumsAt 1070)

/-- The row of the node `1070` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1070_check : forcingRowCheckAt 1070 forcingRowSums1070 = true := by
  cega

/-- The stored value of the row of the node `1071`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1071 : ℕ :=
  computed_nat% (forcingRowSumsAt 1071)

/-- The row of the node `1071` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1071_check : forcingRowCheckAt 1071 forcingRowSums1071 = true := by
  cega

/-- The stored value of the row of the node `1072`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1072 : ℕ :=
  computed_nat% (forcingRowSumsAt 1072)

/-- The row of the node `1072` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1072_check : forcingRowCheckAt 1072 forcingRowSums1072 = true := by
  cega

/-- The stored values of the rows `1064` to `1071`. -/
def forcingRowSumsList133 : List ℕ := [
  forcingRowSums1065, forcingRowSums1066, forcingRowSums1067, forcingRowSums1068,
  forcingRowSums1069, forcingRowSums1070, forcingRowSums1071, forcingRowSums1072]

/-- The rows `1064` to `1071` pass the kernel check with their stored values. -/
theorem forcingRows_check133 : ∀ r < 8,
    forcingRowCheckAt (1064 + r + 1) (forcingRowSumsList133.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1065_check
  · exact forcingRowSums1066_check
  · exact forcingRowSums1067_check
  · exact forcingRowSums1068_check
  · exact forcingRowSums1069_check
  · exact forcingRowSums1070_check
  · exact forcingRowSums1071_check
  · exact forcingRowSums1072_check

end NavierStokes.Nonuniqueness.Exact.November
